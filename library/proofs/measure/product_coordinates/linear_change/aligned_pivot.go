package linear_change

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
)

func alignedPivotMeasure(
	ctx *Script,
	appendMeasure *GoalStackNode,
	maps coordinateTransformFacts,
	determinantFacts coordinateDeterminantFacts,
	block coordinateBlockFacts,

) *GoalStackNode {
	type vector = Fun[Nat, Real]
	type vectorMap = Fun[vector, vector]
	type realMatrix = Fun2[Nat, Nat, Real]
	type pair = Prod[vector, Real]
	type vectorMeasure = Fun[Set[vector], ExtendedNonnegReal]
	appendMembership := ctx.Lemma("∀n:num. "+
		"∀F:((num → real) → num → real). "+
		"∀E:set(num → real). "+
		"∀y:(num → real). "+
		"∀t:real. "+
		"    (y, t) ∈ «appendPull»(n, F, E) ⇔ y ∈ «space»(n) ∧ F(«append»(n, y, t)) ∈ E",
		func(
			a *Argument,
			n *Expr[Nat],
			F *Arrow[vector, vector],
			E *Expr[Set[vector]],
			y *Expr[vector],
			t *Expr[Real],
		) {
			appended := a.Have(
				"appending a scalar gives a point of the successor carrier",
				"y ∈ «space»(n) ⇒ «append»(n, y, t) ∈ «space»(suc(n))",
				Derive(func(b *Argument) {
					padded := b.Assume()
					b.Show(
						"the extra coordinate extends the padded vector",
						BySets(padded, At(product_coordinates.AppendVector, n, y, t)))
				}))
			a.Show(
				"unfold the two preimages at the appended point",
				BySets(
					appended,
					set_product.InCross.At(a.TermAs[Set[vector]]("«space»(n)"), a.TermAs[Set[Real]]("𝕌"), y, t),
					pairs.Fst.At(y, t),
					pairs.Snd.At(y, t)))
		})
	scalarSections := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀E:set(num → real). ∀y:(num → real).",
		Hypotheses: []string{
			"matrix_over(real_ring, suc(n), M)",
			"M(n, n) ≠ &0",
			"matrix_over(real_ring, n, «schurBlock»(n, M))",
			"y ∈ «space»(n)",
		},
		Conclusion: "{t:real | (y, t) ∈ «inputPairEvent»(n, M, E)} = " +
			"preimage_on(𝕌, «blockScalar»(n, M, y), {s:real | (y, s) ∈ «upperPairEvent»(n, M, E)})",
	}, func(
		a *Argument,
		n *Expr[Nat],
		M *Expr[realMatrix],
		E *Expr[Set[vector]],
		y *Expr[vector],
		over, nonzero, smaller, inSpace Fact,
	) {
		a.Do(Simp(Fwd(set_basic.Extension)))
		t := a.FixAs[Real]("t")
		s := a.TermAs[Real]("«blockScalar»(n, M, y, t)")
		original := a.TermAs[vectorMap]("«act»(suc(n), M)")
		upper := a.TermAs[vectorMap]("«act»(suc(n), «blockUpper»(n, M))")
		actions := a.Have(
			"the scalar substitution followed by the upper action is the original action",
			"«act»(suc(n), M, «append»(n, y, t)) = "+
				"«act»(suc(n), «blockUpper»(n, M), «append»(n, y, «blockScalar»(n, M, y, t)))",
			By(over, nonzero, smaller, At(block.factoredAction, n, M, y, t), At(block.upperAction, n, M, y, s)))
		old := a.Have(
			"membership in the original fibre is membership of the original action",
			"(y, t) ∈ «inputPairEvent»(n, M, E) ⇔ «act»(suc(n), M, «append»(n, y, t)) ∈ E",
			By(inSpace, At(appendMembership, n, original, E, y, t)))
		new := a.Have(
			"the substituted scalar lies in the upper fibre exactly when the upper action lies in the event",
			"(y, «blockScalar»(n, M, y, t)) ∈ «upperPairEvent»(n, M, E) ⇔ "+
				"«act»(suc(n), «blockUpper»(n, M), «append»(n, y, «blockScalar»(n, M, y, t))) ∈ E",
			By(inSpace, At(appendMembership, n, upper, E, y, s)))
		fibreMembership := a.Have(
			"membership in the scalar fibre is membership of the paired point",
			"t ∈ {r:real | (y, r) ∈ «inputPairEvent»(n, M, E)} ⇔ (y, t) ∈ «inputPairEvent»(n, M, E)",
			BySets())
		preimageMembership := a.Have(
			"scalar preimage membership evaluates the affine coordinate",
			"t ∈ preimage_on(𝕌, «blockScalar»(n, M, y), {r:real | (y, r) ∈ «upperPairEvent»(n, M, E)}) ⇔ "+
				"(y, «blockScalar»(n, M, y, t)) ∈ «upperPairEvent»(n, M, E)",
			BySets())
		a.Show(
			"the scalar preimage therefore gives the original fibre",
			By(fibreMembership, preimageMembership, actions, old, new))
	})
	vectorSections := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀M:(num → num → real). ∀E:set(num → real). ∀t:real.",
		Hypotheses: []string{"matrix_over(real_ring, n, «schurBlock»(n, M))"},
		Conclusion: "{y:num → real | (y, t) ∈ «upperPairEvent»(n, M, E)} = " +
			"preimage_on(«space»(n), " +
			"    «fibreVector»(n, M, t), " +
			"    {z:num → real | (z, t) ∈ «outputPairEvent»(n, E)})",
	}, func(
		a *Argument,
		n *Expr[Nat],
		M *Expr[realMatrix],
		E *Expr[Set[vector]],
		t *Expr[Real],
		shape Fact,
	) {
		a.Do(Simp(Fwd(set_basic.Extension)))
		x := a.FixAs[vector]("x")
		z := a.TermAs[vector]("«fibreVector»(n, M, t, x)")
		shift := a.TermAs[vector]("«blockShift»(n, M, t)")
		action := a.TermAs[vector]("«act»(n, «schurBlock»(n, M), x)")
		smaller := a.TermAs[realMatrix]("«schurBlock»(n, M)")
		upper := a.TermAs[vectorMap]("«act»(suc(n), «blockUpper»(n, M))")
		identity := a.TermAs[vectorMap]("λy:(num → real). y")
		image := a.Have(
			"the affine vector fibre maps into the shorter coordinate carrier",
			"«fibreVector»(n, M, t, x) ∈ «space»(n)",
			BySets(
				shape,
				At(maps.matrixLands, n, smaller, x),
				At(block.vectorShift, n, M, t),
				At(vec_space.VecAdd.Read(real_ring.CommRing), n, action, shift)))
		old := a.Have(
			"upper fibre membership reads the appended upper action",
			"(x, t) ∈ «upperPairEvent»(n, M, E) ⇔ "+
				"x ∈ «space»(n) ∧ «act»(suc(n), «blockUpper»(n, M), «append»(n, x, t)) ∈ E",
			By(At(appendMembership, n, upper, E, x, t)))
		new := a.Have(
			"output fibre membership reads the appended affine vector",
			"(«fibreVector»(n, M, t, x), t) ∈ «outputPairEvent»(n, E) ⇔ "+
				"«append»(n, «fibreVector»(n, M, t, x), t) ∈ E",
			By(image, At(appendMembership, n, identity, E, z, t)))
		actions := a.Have(
			"the upper matrix leaves the scalar fixed and acts affinely in the shorter block",
			"«act»(suc(n), «blockUpper»(n, M), «append»(n, x, t)) = «append»(n, «fibreVector»(n, M, t, x), t)",
			By(shape, At(block.upperAction, n, M, x, t)))
		fibreMembership := a.Have(
			"membership in the upper fibre is membership of the paired point",
			"x ∈ {y:num → real | (y, t) ∈ «upperPairEvent»(n, M, E)} ⇔ (x, t) ∈ «upperPairEvent»(n, M, E)",
			BySets())
		preimageMembership := a.Have(
			"vector preimage membership requires a padded source and its affine image",
			"x ∈ "+
				"preimage_on(«space»(n), "+
				"    «fibreVector»(n, M, t), "+
				"    {z:num → real | (z, t) ∈ «outputPairEvent»(n, E)}) ⇔ "+
				"x ∈ «space»(n) ∧ («fibreVector»(n, M, t, x), t) ∈ «outputPairEvent»(n, E)",
			BySets())
		a.Show(
			"the vector preimage therefore gives the upper fibre",
			By(fibreMembership, preimageMembership, actions, old, new))
	})

	return ctx.Lemma(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀E:set(num → real).",
		Hypotheses: []string{
			"matrix_over(real_ring, suc(n), M)",
			"M(n, n) ≠ &0",
			"E ∈ «borel»(suc(n))",
			"∀J:set(num → real). " +
				"    J ∈ «borel»(n) ⇒ " +
				"    «schurWeight»(n, M) * " +
				"    product_lebesgue(n, preimage_on(«space»(n), «act»(n, «schurBlock»(n, M)), J)) = " +
				"    product_lebesgue(n, J)",
		},
		Conclusion: "«detWeight»(suc(n), M) * " +
			"product_lebesgue(suc(n), preimage_on(«space»(suc(n)), «act»(suc(n), M), E)) = " +
			"product_lebesgue(suc(n), E)",
	}, func(a *Argument, n *Expr[Nat], M *Expr[realMatrix], E *Expr[Set[vector]],
		matrixOver, nonzero, event, inductiveWeight Fact,
	) {
		next := a.TermAs[Nat]("suc(n)")
		space := a.TermAs[Set[vector]]("«space»(n)")
		borel := a.TermAs[Set[Set[vector]]]("«borel»(n)")
		fullSpace := a.TermAs[Set[vector]]("«space»(suc(n))")
		fullBorel := a.TermAs[Set[Set[vector]]]("«borel»(suc(n))")
		measure := a.TermAs[vectorMeasure]("product_lebesgue(n)")
		universe := a.TermAs[Set[Real]]("𝕌")
		lineBorel := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
		lineMeasure := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		appendPairs := a.TermAs[Set[pair]]("«appendPairs»(n)")
		appendEvents := a.TermAs[Set[Set[pair]]]("«appendEvents»(n)")
		appendMap := a.TermAs[Fun[pair, vector]]("«appendMap»(n)")
		smaller := a.TermAs[realMatrix]("«schurBlock»(n, M)")
		upper := a.TermAs[realMatrix]("«blockUpper»(n, M)")
		pivot := a.TermAs[Real]("M(n, n)")
		detSmaller := a.TermAs[Real]("determinant(real_ring, n, «schurBlock»(n, M))")
		scalarWeight := a.TermAs[ExtendedNonnegReal]("«lastWeight»(n, M)")
		shortWeight := a.TermAs[ExtendedNonnegReal]("«schurWeight»(n, M)")
		inputPair := a.TermAs[Set[pair]]("«inputPairEvent»(n, M, E)")
		upperPair := a.TermAs[Set[pair]]("«upperPairEvent»(n, M, E)")
		outputPair := a.TermAs[Set[pair]]("«outputPairEvent»(n, E)")
		inputPreimage := a.TermAs[Set[vector]]("preimage_on(«space»(suc(n)), «act»(suc(n), M), E)")
		blocks := a.Conjuncts(
			GroupPremises(matrixOver, nonzero, At(determinantFacts.determinantSchur, n, M)),
			"the Schur block is a real matrix",
			"the determinant factors across the pivot and the Schur block")
		weights := a.Have(
			"the determinant weight is the product of the two fibre weights",
			"«detWeight»(suc(n), M) = «lastWeight»(n, M) * «schurWeight»(n, M)",
			By(
				blocks[1],
				real_sgn_abs.AbsMul.At(pivot, detSmaller),
				real_sgn_abs.AbsNonneg.At(pivot),
				extended_nonneg_real.OfRealMul.At(
					a.TermAs[Real]("|M(n, n)|"), a.TermAs[Real]("|determinant(real_ring, n, «schurBlock»(n, M))|"))))
		inputBorel := a.Have(
			"the full matrix pulls the target event back to a Borel event",
			"preimage_on(«space»(suc(n)), «act»(suc(n), M), E) ∈ «borel»(suc(n))",
			By(
				matrixOver,
				event,
				At(maps.linearMeasurable, next, M),
				measurable_space.MeasurableMapDef.At(
					fullSpace, fullBorel, fullSpace, fullBorel, a.TermAs[vectorMap]("«act»(suc(n), M)"))))
		upperBorel := a.Have(
			"the upper block also pulls the target back to a Borel event",
			"preimage_on(«space»(suc(n)), «act»(suc(n), «blockUpper»(n, M)), E) ∈ «borel»(suc(n))",
			By(
				event,
				At(block.upperShape, n, M),
				At(maps.linearMeasurable, next, upper),
				measurable_space.MeasurableMapDef.At(
					fullSpace,
					fullBorel,
					fullSpace,
					fullBorel,
					a.TermAs[vectorMap]("«act»(suc(n), «blockUpper»(n, M))"))))
		inCarrier := a.Have(
			"the target Borel event lies in its padded carrier",
			"E ⊆ «space»(suc(n))",
			BySets(
				event,
				product_coordinates.BorelSetsSigmaAlgebra.At(next),
				sigma_algebra.SigmaAlgebraOnDef.At(fullSpace, fullBorel)))
		identity := a.Have(
			"the identity preimage of this event is the event itself",
			"preimage_on(«space»(suc(n)), λx:(num → real). x, E) = E",
			BySets(inCarrier))
		upperEvent := a.Have(
			"the upper preimage becomes an event in the mixed coordinate product",
			"«upperPairEvent»(n, M, E) ∈ «appendEvents»(n)",
			By(
				upperBorel,
				product_coordinates.AppendMeasurable.At(n),
				measurable_space.MeasurableMapDef.At(appendPairs, appendEvents, fullSpace, fullBorel, appendMap)))
		outputEvent := a.Have(
			"the target event becomes an event in the mixed coordinate product",
			"«outputPairEvent»(n, E) ∈ «appendEvents»(n)",
			By(
				identity,
				event,
				product_coordinates.AppendMeasurable.At(n),
				measurable_space.MeasurableMapDef.At(appendPairs, appendEvents, fullSpace, fullBorel, appendMap)))

		scalarLaw := a.Have(
			"the scalar affine change gives the last-coordinate fibre weight",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"y ∈ «space»(n)",
				},
				Conclusion: "«lastWeight»(n, M) * " +
					"lebesgue_outer_measure({t:real | (y, t) ∈ «inputPairEvent»(n, M, E)}) = " +
					"lebesgue_outer_measure({s:real | (y, s) ∈ «upperPairEvent»(n, M, E)})",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[vector]("y")
				inSpace := b.Assume()
				b.Show(
					"measure the scalar affine preimage of the upper fibre",
					By(
						matrixOver,
						nonzero,
						blocks[0],
						inSpace,
						At(scalarSections, n, M, E, y),
						LebesgueAffinePreimage.At(pivot, b.TermAs[Real]("«blockRow»(n, M, n, y)"),
							b.TermAs[Set[Real]]("{s:real | (y, s) ∈ «upperPairEvent»(n, M, E)}"))))
			}))
		scalarPush := a.Have(
			"integrating the scalar fibre weights gives the upper event mass",
			"«lastWeight»(n, M) * «mixedMeasure»(n, «inputPairEvent»(n, M, E)) = "+
				"«mixedMeasure»(n, «upperPairEvent»(n, M, E))",
			By(
				product_coordinates.ProductLebesgueMeasureOn.At(n),
				scalarLaw,
				real_sgn_abs.AbsNonneg.At(pivot),
				product_coordinates.ProductFibreWeight.At(
					space,
					borel,
					measure,
					lineMeasure,
					inputPair,
					upperPair,
					a.TermAs[Real]("|M(n, n)|"))))

		vectorLaw := a.Have(
			"the affine Schur action gives the shorter-block fibre weight",
			Statement{
				Binders: "∀t:real.",
				Hypotheses: []string{
					"t ∈ 𝕌",
				},
				Conclusion: "«schurWeight»(n, M) * " +
					"product_lebesgue(n, {y:num → real | (y, t) ∈ «upperPairEvent»(n, M, E)}) = " +
					"product_lebesgue(n, {z:num → real | (z, t) ∈ «outputPairEvent»(n, E)})",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				inLine := b.Assume()
				section := b.TermAs[Set[vector]]("{z:num → real | (z, t) ∈ «outputPairEvent»(n, E)}")
				shift := b.TermAs[vector]("«blockShift»(n, M, t)")
				measurableSection := b.Have(
					"the output section is Borel in the shorter coordinates",
					"{z:num → real | (z, t) ∈ «outputPairEvent»(n, E)} ∈ «borel»(n)",
					By(
						outputEvent,
						inLine,
						product_coordinates.BorelSetsSigmaAlgebra.At(n),
						lebesgue_measure.LebesgueSigmaAlgebra,
						product_coordinates.ReverseSectionMeasurable.At(
							space,
							borel,
							universe,
							lineBorel,
							outputPair,
							t)))
				b.Show(
					"apply the shorter linear weight after translating the vector fibre",
					By(
						measurableSection,
						blocks[0],
						At(block.vectorShift, n, M, t),
						inductiveWeight,
						At(vectorSections, n, M, E, t),
						At(maps.affineWeight, n, smaller, shift, section,
							b.TermAs[Real]("|determinant(real_ring, n, «schurBlock»(n, M))|"))))
			}))
		vectorPush := a.Have(
			"integrating the vector fibre weights gives the target event mass",
			"«schurWeight»(n, M) * «mixedMeasure»(n, «upperPairEvent»(n, M, E)) = "+
				"«mixedMeasure»(n, «outputPairEvent»(n, E))",
			By(
				product_coordinates.ProductLebesgueSigmaFinite.At(n),
				lebesgue_measure.LebesgueSigmaFinite,
				upperEvent,
				outputEvent,
				vectorLaw,
				real_sgn_abs.AbsNonneg.At(detSmaller),
				product_coordinates.ReverseFibreWeight.At(
					space,
					borel,
					measure,
					universe,
					lineBorel,
					lineMeasure,
					upperPair,
					outputPair,
					a.TermAs[Real]("|determinant(real_ring, n, «schurBlock»(n, M))|"))))
		inputMass := a.Have(
			"appending the source coordinates recovers the full matrix preimage mass",
			"«mixedMeasure»(n, «inputPairEvent»(n, M, E)) = "+
				"product_lebesgue(suc(n), preimage_on(«space»(suc(n)), «act»(suc(n), M), E))",
			By(inputBorel, At(appendMeasure, n, inputPreimage)))
		outputMass := a.Have(
			"appending the target coordinates recovers the full target mass",
			"«mixedMeasure»(n, «outputPairEvent»(n, E)) = product_lebesgue(suc(n), E)",
			By(identity, event, At(appendMeasure, n, E)))
		a.Show(
			"multiply the last-coordinate and Schur weights to get the full determinant weight",
			By(
				weights,
				scalarPush,
				vectorPush,
				inputMass,
				outputMass,
				extended_nonneg_real.MulComm.At(scalarWeight, shortWeight),
				extended_nonneg_real.MulAssoc.At(
					shortWeight,
					scalarWeight,
					a.TermAs[ExtendedNonnegReal]("«mixedMeasure»(n, «inputPairEvent»(n, M, E))"))))
	})
}
