package linear_change

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

func linearChangeZeroDimension(ctx *Script) *GoalStackNode {
	type vector = Fun[Nat, Real]
	type realMatrix = Fun2[Nat, Nat, Real]
	return ctx.Lemma(Statement{
		Binders: "∀M:(num → num → real). ∀l u:(num → real).",
		Hypotheses: []string{
			"matrix_over(real_ring, 0, M)",
			"∀i:num. i < 0 ⇒ l(i) ≤ u(i)",
		},
		Conclusion: "«detWeight»(0, M) * " +
			"product_lebesgue(0, preimage_on(«space»(0), «act»(0, M), euclidean_box⟨0⟩(l, u))) = " +
			"extended_of_real(«volume»(0, l, u))",
	}, func(a *Argument, M *Expr[realMatrix], l, u *Expr[vector], over, ordered Fact) {
		zero := a.TermAs[Nat]("0")
		entries := a.Have(
			"all entries lie outside the empty active block",
			"∀i j:num. 0 ≤ i ∨ 0 ≤ j ⇒ M(i, j) = &0",
			By(over, At(matrix.MatrixOverEntries.Read(real_ring.CommRingOn), zero, M)))

		matrixIdentity := a.Have(
			"a padded matrix of size zero is the identity at that size",
			"M = matrix_identity(real_ring, 0)",
			Funext(),
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				b.Show(
					"both entries are zero",
					Simp(Fwd(matrix.MatrixIdentityDef), Fwd(real_ring.RealRingDef)),
					ByArith(entries.At(i, j)))
			}))
		detOne := a.Have(
			"the size-zero determinant is one",
			"determinant(real_ring, 0, M) = &1",
			By(
				Normalized,
				matrixIdentity,
				At(determinant.DeterminantIdentity.Read(real_ring.CommRingOn), zero)))
		one := a.TermAs[Real]("&1")
		weightOne := a.Have(
			"the absolute determinant weight is one",
			"«detWeight»(0, M) = extended_of_real(&1)",
			ByArith(detOne, real_sgn_abs.AbsFixedIffNonneg.At(one)))
		actsAsIdentity := a.Have(
			"the empty matrix fixes every padded vector",
			"∀x:(num → real). vec⟨0⟩(&0, x) ⇒ «act»(0, M, x) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[vector]("x")
				padded := b.Assume()
				b.Show(
					"use the identity matrix on the zero-dimensional carrier",
					By(
						Normalized,
						matrixIdentity,
						padded,
						At(matrix.MatrixActIdentity.Read(real_ring.CommRing), zero, x)))
			}))
		preimage := a.Have(
			"the zero-dimensional box is its own preimage",
			"preimage_on(«space»(0), «act»(0, M), euclidean_box⟨0⟩(l, u)) = euclidean_box⟨0⟩(l, u)",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				x := b.FixAs[vector]("x")
				membership := b.Have(
					"preimage membership requires a padded source and its image in the box",
					"x ∈ preimage_on(«space»(0), «act»(0, M), euclidean_box⟨0⟩(l, u)) ⇔ "+
						"vec⟨0⟩(&0, x) ∧ «act»(0, M, x) ∈ euclidean_box⟨0⟩(l, u)",
					BySets())
				b.Iff()
				b.Forward(
					"a point of the preimage is a fixed point in the box",
					func(c *Argument, input Fact) {
						padded := c.Have(
							"the preimage point is padded",
							"vec⟨0⟩(&0, x)",
							By(input, membership))
						fixed := c.Have(
							"the matrix fixes that padded point",
							"«act»(0, M, x) = x",
							By(padded, actsAsIdentity.At(x)))
						c.Show(
							"the image membership is the point membership",
							By(input, membership, fixed))
					})
				b.Backward(
					"every point of the box lies in its preimage",
					func(c *Argument, inBox Fact) {
						padded := c.Have(
							"the box point is padded",
							"vec⟨0⟩(&0, x)",
							BySets(inBox, At(euclidean_topology.BoxDef, zero, l, u)))
						fixed := c.Have(
							"the matrix fixes the box point",
							"«act»(0, M, x) = x",
							By(padded, actsAsIdentity.At(x)))
						c.Show(
							"the padded point maps into the box",
							By(membership, padded, inBox, fixed))
					})
			}))
		mass := a.TermAs[ExtendedNonnegReal]("product_lebesgue(0, euclidean_box⟨0⟩(l, u))")
		a.Show(
			"the zero-dimensional box has its prescribed unit volume",
			By(
				weightOne,
				preimage,
				ordered,
				At(product_coordinates.BoxMeasure, zero, l, u),
				extended_nonneg_real.MulComm.At(a.TermAs[ExtendedNonnegReal]("extended_of_real(&1)"), mass),
				extended_nonneg_real.MulOne.At(mass)))
	})
}

func alignLastPivot(
	ctx *Script,
	maps coordinateTransformFacts,
	swap coordinateSwapFacts,
) *GoalStackNode {
	type vector = Fun[Nat, Real]
	type vectorMap = Fun[vector, vector]
	type realMatrix = Fun2[Nat, Nat, Real]
	return ctx.Lemma(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀l u:(num → real).",
		Hypotheses: []string{
			"matrix_over(real_ring, suc(n), M)",
			"determinant(real_ring, suc(n), M) ≠ &0",
			"∀N:(num → num → real). " +
				"    matrix_over(real_ring, suc(n), N) ∧ determinant(real_ring, suc(n), N) ≠ &0 ∧ N(n, n) ≠ &0 ⇒ " +
				"    «detWeight»(suc(n), N) * " +
				"    product_lebesgue(suc(n), " +
				"        preimage_on(«space»(suc(n)), «act»(suc(n), N), euclidean_box⟨suc(n)⟩(l, u))) = " +
				"    extended_of_real(«volume»(suc(n), l, u))",
		},
		Conclusion: "«detWeight»(suc(n), M) * " +
			"product_lebesgue(suc(n), " +
			"    preimage_on(«space»(suc(n)), «act»(suc(n), M), euclidean_box⟨suc(n)⟩(l, u))) = " +
			"extended_of_real(«volume»(suc(n), l, u))",
	}, func(
		a *Argument,
		n *Expr[Nat],
		M *Expr[realMatrix],
		l, u *Expr[vector],
		over, nonsingular, aligned Fact,
	) {
		next := a.TermAs[Nat]("suc(n)")
		lastActive := a.Have(
			"the last row is in the active range",
			"n < suc(n)",
			ByArith())
		j, pivot := a.ObtainAs[Nat](
			"choose a nonzero entry in the last row",
			"∃j:num. j < suc(n) ∧ M(n, j) ≠ &0",
			Named("j"),
			By(nonsingular, lastActive, At(swap.rowPivot, next, M, n)))
		a.Cases(a.Term("j = n"))
		a.When(
			"the pivot is already aligned",
			func(b *Argument, same Fact) {
				b.Show(
					"apply the aligned last-row formula",
					By(over, nonsingular, pivot, same, aligned.At(M)))
			})
		a.Otherwise(
			"move the pivot to the final column",
			func(b *Argument, distinct Fact) {
				swapped := b.TermAs[realMatrix]("«swapColumns»(j, n, M)")
				originalAction := b.TermAs[vectorMap]("«act»(suc(n), M)")
				carrier := b.TermAs[Set[vector]]("«space»(suc(n))")
				borel := b.TermAs[Set[Set[vector]]]("«borel»(suc(n))")
				targetPreimage := b.TermAs[Set[vector]](
					"preimage_on(«space»(suc(n)), «act»(suc(n), M), euclidean_box⟨suc(n)⟩(l, u))")
				oldDet := b.TermAs[Real]("determinant(real_ring, suc(n), M)")
				newDet := b.TermAs[Real]("determinant(real_ring, suc(n), «swapColumns»(j, n, M))")
				newShape := b.Have(
					"the swapped columns still give a padded matrix",
					"matrix_over(real_ring, suc(n), «swapColumns»(j, n, M))",
					By(over, pivot, lastActive, At(swap.columnShape, next, j, n, M)))
				absolute := b.Have(
					"the column transposition preserves the determinant weight",
					"|determinant(real_ring, suc(n), «swapColumns»(j, n, M))| = |determinant(real_ring, suc(n), M)|",
					By(over, pivot, lastActive, distinct, At(swap.columnWeight, next, j, n, M)))
				newNonsingular := b.Have(
					"the reordered matrix remains nonsingular",
					"determinant(real_ring, suc(n), «swapColumns»(j, n, M)) ≠ &0",
					By(
						nonsingular,
						absolute,
						real_sgn_abs.AbsPosIffNonzero.At(oldDet),
						real_sgn_abs.AbsPosIffNonzero.At(newDet)))
				alignedEntry := b.Have(
					"the last diagonal entry is now the chosen nonzero pivot",
					"«swapColumns»(j, n, M, n, n) ≠ &0",
					ByArith(pivot, distinct, symmetric_group.MapTransposition.At(j, n, n)))
				boxFormula := b.Have(
					"the aligned formula computes the swapped matrix preimage",
					"«detWeight»(suc(n), «swapColumns»(j, n, M)) * "+
						"product_lebesgue(suc(n), "+
						"    preimage_on(«space»(suc(n)), "+
						"        «act»(suc(n), «swapColumns»(j, n, M)), "+
						"        euclidean_box⟨suc(n)⟩(l, u))) = "+
						"extended_of_real(«volume»(suc(n), l, u))",
					By(newShape, newNonsingular, alignedEntry, aligned.At(swapped)))
				preimageBorel := b.Have(
					"the matrix preimage of the box is Borel",
					"preimage_on(«space»(suc(n)), «act»(suc(n), M), euclidean_box⟨suc(n)⟩(l, u)) ∈ «borel»(suc(n))",
					By(
						over,
						At(product_coordinates.BoxBorel, next, l, u),
						At(maps.linearMeasurable, next, M),
						measurable_space.MeasurableMapDef.At(carrier, borel, carrier, borel, originalAction)))
				lands := b.Have(
					"the active coordinate permutation maps the carrier into itself",
					"∀x:(num → real). vec⟨suc(n)⟩(&0, x) ⇒ vec⟨suc(n)⟩(&0, «swapVector»(j, n, x))",
					Derive(func(c *Argument) {
						x := c.FixAs[vector]("x")
						inSpace := c.Assume()
						c.Show(
							"permuting active coordinates preserves padding",
							By(inSpace, pivot, lastActive, At(swap.swapLands, next, j, n, x)))
					}))
				composition := b.Have(
					"the swapped matrix acts by first swapping input coordinates",
					"«act»(suc(n), «swapColumns»(j, n, M)) = λx:(num → real). «act»(suc(n), M, «swapVector»(j, n, x))",
					Funext(),
					Derive(func(c *Argument) {
						x := c.FixAs[vector]("x")
						c.Show(
							"reindex the matrix row action",
							By(pivot, lastActive, At(swap.columnAction, next, j, n, M, x)))
					}))
				preimages := b.Have(
					"the swapped matrix preimage is the permuted original preimage",
					"preimage_on(«space»(suc(n)), "+
						"    «act»(suc(n), «swapColumns»(j, n, M)), "+
						"    euclidean_box⟨suc(n)⟩(l, u)) = "+
						"preimage_on(«space»(suc(n)), "+
						"    «swapVector»(j, n), "+
						"    preimage_on(«space»(suc(n)), «act»(suc(n), M), euclidean_box⟨suc(n)⟩(l, u)))",
					composition.Rw(),
					BySets(lands))
				b.Show(
					"permuting the preimage preserves its measure and the matrix weight",
					By(
						absolute,
						preimageBorel,
						pivot,
						lastActive,
						boxFormula,
						preimages,
						At(swap.swapMeasure, next, j, n, targetPreimage)))
			})
	})
}

func linearBoxWeights(
	ctx *Script,
	maps coordinateTransformFacts,
	swaps coordinateSwapFacts,
	determinants coordinateDeterminantFacts,
	alignedMeasure *GoalStackNode,
) *GoalStackNode {
	type vector = Fun[Nat, Real]
	type realMatrix = Fun2[Nat, Nat, Real]
	type vectorMap = Fun[vector, vector]
	base := linearChangeZeroDimension(ctx)
	align := alignLastPivot(ctx, maps, swaps)
	pivotStep := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀N:(num → num → real). ∀l u:(num → real).",
		Hypotheses: []string{
			"∀M:(num → num → real). ∀a b:(num → real). " +
				"    matrix_over(real_ring, n, M) ∧ " +
				"    determinant(real_ring, n, M) ≠ &0 ∧ " +
				"    (∀i:num. i < n ⇒ a(i) ≤ b(i)) ⇒ " +
				"    «detWeight»(n, M) * " +
				"    product_lebesgue(n, preimage_on(«space»(n), «act»(n, M), euclidean_box⟨n⟩(a, b))) = " +
				"    extended_of_real(«volume»(n, a, b))",
			"matrix_over(real_ring, suc(n), N)",
			"determinant(real_ring, suc(n), N) ≠ &0",
			"N(n, n) ≠ &0",
			"∀i:num. i < suc(n) ⇒ l(i) ≤ u(i)",
		},
		Conclusion: "«detWeight»(suc(n), N) * " +
			"product_lebesgue(suc(n), " +
			"    preimage_on(«space»(suc(n)), «act»(suc(n), N), euclidean_box⟨suc(n)⟩(l, u))) = " +
			"extended_of_real(«volume»(suc(n), l, u))",
	}, func(
		c *Argument,
		n *Expr[Nat],
		N *Expr[realMatrix],
		l, u *Expr[vector],
		shorter, padded, nonsingular, pivot, ordered Fact,
	) {
		next := c.TermAs[Nat]("suc(n)")
		box := c.TermAs[Set[vector]]("euclidean_box⟨suc(n)⟩(l, u)")
		block := c.TermAs[realMatrix]("«schurBlock»(n, N)")
		blockDet := c.TermAs[Real]("determinant(real_ring, n, «schurBlock»(n, N))")
		blockScale := c.TermAs[Real]("|determinant(real_ring, n, «schurBlock»(n, N))|")
		split := c.Conjuncts(
			GroupPremises(padded, pivot, At(determinants.determinantSchur, n, N)),
			"the Schur block is a shorter real matrix",
			"the determinant splits into pivot times Schur determinant")
		blockNonsingular := c.Have(
			"the Schur block has nonzero determinant",
			"determinant(real_ring, n, «schurBlock»(n, N)) ≠ &0",
			By(nonsingular, split[1], real_ring.MulRightZero.At(c.TermAs[Real]("N(n, n)"))))
		boxWeights := c.Have(
			"apply the induction hypothesis to the Schur block",
			Statement{
				Binders: "∀a b:(num → real).",
				Hypotheses: []string{
					"∀i:num. i < n ⇒ a(i) ≤ b(i)",
				},
				Conclusion: "«schurWeight»(n, N) * " +
					"product_lebesgue(n, " +
					"    preimage_on(«space»(n), «act»(n, «schurBlock»(n, N)), euclidean_box⟨n⟩(a, b))) = " +
					"extended_of_real(«volume»(n, a, b))",
			},
			Derive(func(d *Argument) {
				a, b := d.FixAs[vector]("a"), d.FixAs[vector]("b")
				ordered := d.Assume()
				d.Show(
					"the shorter box formula applies to the nonsingular Schur block",
					By(split[0], blockNonsingular, ordered, shorter.At(block, a, b)))
			}))
		blockWeights := c.Have(
			"box measure uniqueness extends the Schur weight to all Borel sets",
			Statement{
				Binders: "∀J:set(num → real).",
				Hypotheses: []string{
					"J ∈ «borel»(n)",
				},
				Conclusion: "«schurWeight»(n, N) * " +
					"product_lebesgue(n, preimage_on(«space»(n), «act»(n, «schurBlock»(n, N)), J)) = " +
					"product_lebesgue(n, J)",
			},
			Derive(func(d *Argument) {
				J := d.FixAs[Set[vector]]("J")
				inBorel := d.Assume()
				d.Show(
					"the shorter action has the Borel weight determined by its box volumes",
					By(
						split[0],
						boxWeights,
						inBorel,
						real_sgn_abs.AbsNonneg.At(blockDet),
						At(maps.linearMeasurable, n, block),
						At(maps.weightsFromBoxes, n, d.TermAs[vectorMap]("«act»(n, «schurBlock»(n, N))"), blockScale, J)))
			}))
		weighted := c.Have(
			"the aligned pivot law gives the full Borel preimage weight for the box",
			"«detWeight»(suc(n), N) * "+
				"product_lebesgue(suc(n), "+
				"    preimage_on(«space»(suc(n)), «act»(suc(n), N), euclidean_box⟨suc(n)⟩(l, u))) = "+
				"product_lebesgue(suc(n), euclidean_box⟨suc(n)⟩(l, u))",
			By(
				padded,
				pivot,
				blockWeights,
				At(product_coordinates.BoxBorel, next, l, u),
				At(alignedMeasure, n, N, box)))
		c.Show(
			"the box has the prescribed successor volume",
			By(weighted, ordered, At(product_coordinates.BoxMeasure, next, l, u)))
	})
	return ctx.Lemma(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀l u:(num → real).",
		Hypotheses: []string{
			"matrix_over(real_ring, n, M)",
			"determinant(real_ring, n, M) ≠ &0",
			"∀i:num. i < n ⇒ l(i) ≤ u(i)",
		},
		Conclusion: "«detWeight»(n, M) * " +
			"product_lebesgue(n, preimage_on(«space»(n), «act»(n, M), euclidean_box⟨n⟩(l, u))) = " +
			"extended_of_real(«volume»(n, l, u))",
	}, func(a *Argument, n *Expr[Nat]) {
		a.Induct(n)
		a.Base(
			"the empty coordinate space has the size-zero box formula",
			func(b *Argument) {
				M := b.FixAs[realMatrix]("M")
				l, u := b.FixAs[vector]("l"), b.FixAs[vector]("u")
				premises := b.Assume()
				b.Show(
					"the identity on the empty block has determinant one",
					By(premises, At(base, M, l, u)))
			})
		a.Step(
			"append a coordinate and align its pivot",
			func(b *Argument, shorter Fact) {
				M := b.FixAs[realMatrix]("M")
				l, u := b.FixAs[vector]("l"), b.FixAs[vector]("u")
				parts := b.Conjuncts(
					b.Assume(),
					"the successor matrix",
					"its determinant is nonzero",
					"the successor box corners are ordered")
				over, nonsingular, ordered := parts[0], parts[1], parts[2]
				aligned := b.Have(
					"the box formula holds when the last diagonal entry is a pivot",
					Statement{
						Binders: "∀N:(num → num → real).",
						Hypotheses: []string{
							"matrix_over(real_ring, suc(n), N)",
							"determinant(real_ring, suc(n), N) ≠ &0",
							"N(n, n) ≠ &0",
						},
						Conclusion: "«detWeight»(suc(n), N) * " +
							"product_lebesgue(suc(n), " +
							"    preimage_on(«space»(suc(n)), «act»(suc(n), N), euclidean_box⟨suc(n)⟩(l, u))) = " +
							"extended_of_real(«volume»(suc(n), l, u))",
					},
					Derive(func(c *Argument) {
						N := c.FixAs[realMatrix]("N")
						pivots := c.Conjuncts(
							c.Assume(),
							"the aligned matrix is padded",
							"the aligned determinant is nonzero",
							"the final pivot is nonzero")
						c.Show(
							"the Schur step at this box",
							By(shorter, pivots[0], pivots[1], pivots[2], ordered, At(pivotStep, n, N, l, u)))
					}))
				b.Show(
					"aligning any last-row pivot proves the successor case",
					By(over, nonsingular, aligned, At(align, n, M, l, u)))
			})
	})
}

// appendedCoordinateMeasure identifies the mixed product with the Lebesgue
// measure of the padded successor space.
func appendedCoordinateMeasure(ctx *Script) *GoalStackNode {
	type vector = Fun[Nat, Real]
	type linePair = Prod[vector, Real]
	type vectorMeasure = Fun[Set[vector], ExtendedNonnegReal]
	return ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀E:set(num → real).",
		Hypotheses: []string{"E ∈ «borel»(suc(n))"},
		Conclusion: "«appendProduct»(n, " +
			"    product_lebesgue(n), " +
			"    preimage_on(«appendPairs»(n), «appendMap»(n), E)) = " +
			"product_lebesgue(suc(n), E)",
	}, func(a *Argument, n *Expr[Nat], E *Expr[Set[vector]], inBorel Fact) {
		measure := a.TermAs[vectorMeasure]("product_lebesgue(n)")
		next := a.TermAs[Nat]("suc(n)")
		targetMass := a.TermAs[vectorMeasure]("product_lebesgue(suc(n))")
		pairs := a.TermAs[Set[linePair]]("«appendPairs»(n)")
		product := a.TermAs[Fun[Set[linePair], ExtendedNonnegReal]](
			"«appendProduct»(n, product_lebesgue(n))")
		appendMap := a.TermAs[Fun[linePair, vector]]("«appendMap»(n)")
		push := a.TermAs[vectorMeasure](
			"pushforward_measure(«appendPairs»(n), «appendProduct»(n, product_lebesgue(n)), «appendMap»(n))")
		unique := a.Have(
			"the transported measure agrees on every successor Borel event",
			"pushforward_measure(«appendPairs»(n), "+
				"    «appendProduct»(n, product_lebesgue(n)), "+
				"    «appendMap»(n), "+
				"    E) = "+
				"product_lebesgue(suc(n), E)",
			By(
				product_coordinates.ProductLebesgueBoxVolume.At(n),
				product_coordinates.ProductLebesgueBoxVolume.At(next),
				product_coordinates.AppendPushforward.At(n, measure),
				inBorel,
				product_coordinates.BoxMeasureUnique.At(next, push, targetMass, E)))
		a.Show(
			"rewrite the transported mass as the mixed product of the preimage",
			By(unique, measure_space.PushforwardMeasureDef.At(pairs, product, appendMap, E)))
	})
}

// AffinePreimageMeasure — an invertible affine map x ↦ Mx + a of ℝⁿ is Borel
// measurable, and |det M| times the measure of the preimage of a Borel set E
// is the measure of E. By induction on the dimension: a column swap brings a
// nonzero entry to the last pivot; the Schur factorization splits the matrix
// into a block on ℝⁿ and a last row, whose fibre weights |det| of the block
// and |M(n, n)| multiply; on boxes this gives the weighted volume, and
// uniqueness of a measure with given box volumes extends it from boxes to
// Borel sets; translation keeps the weight.
var AffinePreimageMeasure = affinePreimageMeasureThm{family.Add(registry.ProofEntry{
	Name: "AffinePreimageMeasure",
	Key:  "prop_d2d7866ee33a222",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀a:(num → real).",
		Hypotheses: []string{
			"matrix_over(real_ring, n, M)",
			"determinant(real_ring, n, M) ≠ &0",
			"vec⟨n⟩(real_of_num(0), a)",
		},
		Conclusion: "measurable_map(«space»(n), " +
			"    «borel»(n), " +
			"    «space»(n), " +
			"    «borel»(n), " +
			"    «shift»(«act»(n, M), a)) ∧ " +
			"(∀E:set(num → real). " +
			"    E ∈ «borel»(n) ⇒ " +
			"    extended_of_real(|determinant(real_ring, n, M)|) * " +
			"    product_lebesgue(n, preimage_on(«space»(n), «shift»(«act»(n, M), a), E)) = " +
			"    product_lebesgue(n, E))",
		Abbrev: Abbrev{
			{Name: "space", Text: "λn:num. {x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "λn:num. borel_sets(euclidean_topology(n))"},
			{Name: "boxes", Text: "λn:num. " +
				"    {s:set(num → real) | ∃a b:(num → real). s = euclidean_box⟨n⟩(a, b)}"},
			{Name: "volume", Text: "λn:num. λa:(num → real). λb:(num → real). " +
				"    real_product({i:num | i < n}, λi:num. b(i) - a(i))"},
			{Name: "lebesgueSets", Text: "{s:set(real) | lebesgue_measurable(s)}"},
			{Name: "append", Text: "λn:num. λy:(num → real). λt:real. λi:num. COND(i = n, t, y(i))"},
			{Name: "appendMap", Text: "λn:num. λp:prod(num → real, real). «append»(n, fst(p), snd(p))"},
			{Name: "appendPairs", Text: "λn:num. set_cross(«space»(n), 𝕌)"},
			{Name: "appendEvents", Text: "λn:num. product_sigma(«space»(n), «borel»(n), 𝕌, «lebesgueSets»)"},
			{Name: "appendProduct", Text: "λn:num. λm:(set(num → real) → extended_nonneg_real). " +
				"    product_measure(«space»(n), «borel»(n), m, lebesgue_outer_measure)"},
			{Name: "scaledMeasure", Text: "λΩ:set(A). " +
				"λS:set(set(A)). " +
				"λμ:(set(A) → extended_nonneg_real). " +
				"λc:real. " +
				"    density_measure(Ω, S, μ, λx:A. extended_of_real(c))"},
			{Name: "top", Text: "λn:num. euclidean_topology(n)"},
			{Name: "act", Text: "λn:num. λM:(num → num → real). λx:(num → real). " +
				"    matrix_act⟨n⟩(real_add, real_mul, M, x)"},
			{Name: "shift", Text: "λF:((num → real) → num → real). λa:(num → real). λx:(num → real). " +
				"    vec_add(real_add, F(x), a)"},
			{Name: "translate", Text: "λa:(num → real). λx:(num → real). vec_add(real_add, x, a)"},
			{Name: "minus", Text: "λa:(num → real). λb:(num → real). λi:num. a(i) - b(i)"},
			{Name: "pairSwap", Text: "λp:prod(B, A). (snd(p), fst(p))"},
			{Name: "swapPre", Text: "λΩ:set(A). λV:set(B). λE:set(prod(A, B)). " +
				"    preimage_on(set_cross(V, Ω), «pairSwap», E)"},
			{Name: "sectionAt", Text: "λE:set(prod(A, B)). λx:A. {y:B | (x, y) ∈ E}"},
			{Name: "below", Text: "λn:num. {i:num | i < n}"},
			{Name: "groupBelow", Text: "λn:num. symmetric_group(«below»(n))"},
			{Name: "detTerm", Text: "λn:num. λM:(num → num → real). λp:permutation(num). " +
				"    COND(permutation_even(n, p), &1, -&1) * " +
				"    real_product(«below»(n), λi:num. M(i, permutation_map(p, i)))"},
			{Name: "rightShear", Text: "λn:num. λq:(num → real). λi:num. λj:num. " +
				"    COND(i < suc(n) ∧ j < suc(n), COND(i = j, &1, COND(i = n, q(j), &0)), &0)"},
			{Name: "clearCoeff", Text: "λn:num. λM:(num → num → real). λj:num. -(real_inv(M(n, n)) * M(n, j))"},
			{Name: "schurBlock", Text: "λn:num. λM:(num → num → real). λi:num. λj:num. " +
				"    COND(i < n ∧ j < n, M(i, j) + M(i, n) * «clearCoeff»(n, M, j), &0)"},
			{Name: "clearedMatrix", Text: "λn:num. λM:(num → num → real). " +
				"    matrix_product(real_ring, suc(n), M, «rightShear»(n, «clearCoeff»(n, M)))"},
			{Name: "blockRow", Text: "λn:num. λM:(num → num → real). λi:num. λy:(num → real). " +
				"    sum(«below»(n), λj:num. M(i, j) * y(j))"},
			{Name: "pivotRatio", Text: "λn:num. λM:(num → num → real). λi:num. M(i, n) * real_inv(M(n, n))"},
			{Name: "blockScalar", Text: "λn:num. λM:(num → num → real). λy:(num → real). λt:real. " +
				"    M(n, n) * t + «blockRow»(n, M, n, y)"},
			{Name: "blockUpper", Text: "λn:num. λM:(num → num → real). λi:num. λj:num. " +
				"    COND(i < n ∧ j < n, " +
				"        «schurBlock»(n, M, i, j), " +
				"        COND(j = n, COND(i < n, «pivotRatio»(n, M, i), COND(i = n, &1, &0)), &0))"},
			{Name: "blockShift", Text: "λn:num. λM:(num → num → real). λt:real. λi:num. " +
				"    COND(i < n, «pivotRatio»(n, M, i) * t, &0)"},
			{Name: "fibreVector", Text: "λn:num. λM:(num → num → real). λt:real. " +
				"    «shift»(«act»(n, «schurBlock»(n, M)), «blockShift»(n, M, t))"},
			{Name: "appendPull", Text: "λn:num. λF:((num → real) → num → real). λE:set(num → real). " +
				"    preimage_on(«appendPairs»(n), «appendMap»(n), preimage_on(«space»(suc(n)), F, E))"},
			{Name: "inputPairEvent", Text: "λn:num. λM:(num → num → real). λE:set(num → real). " +
				"    «appendPull»(n, «act»(suc(n), M), E)"},
			{Name: "upperPairEvent", Text: "λn:num. λM:(num → num → real). λE:set(num → real). " +
				"    «appendPull»(n, «act»(suc(n), «blockUpper»(n, M)), E)"},
			{Name: "outputPairEvent", Text: "λn:num. λE:set(num → real). " +
				"    «appendPull»(n, λx:(num → real). x, E)"},
			{Name: "lastWeight", Text: "λn:num. λM:(num → num → real). extended_of_real(|M(n, n)|)"},
			{Name: "schurWeight", Text: "λn:num. λM:(num → num → real). " +
				"    extended_of_real(|determinant(real_ring, n, «schurBlock»(n, M))|)"},
			{Name: "detWeight", Text: "λn:num. λM:(num → num → real). " +
				"    extended_of_real(|determinant(real_ring, n, M)|)"},
			{Name: "mixedMeasure", Text: "λn:num. «appendProduct»(n, product_lebesgue(n))"},
			{Name: "cube", Text: "λn:num. λk:num. euclidean_box⟨n⟩(λi:num. -&k, λi:num. &k)"},
			{Name: "swapIndex", Text: "λr:num. λs:num. permutation_map(transposition(r, s))"},
			{Name: "swapVector", Text: "λr:num. λs:num. λx:(num → real). λi:num. x(«swapIndex»(r, s, i))"},
			{Name: "swapColumns", Text: "λr:num. λs:num. λM:(num → num → real). λi:num. λj:num. " +
				"    M(i, «swapIndex»(r, s, j))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type vector = Fun[Nat, Real]
		type vectorMap = Fun[vector, vector]
		type realMatrix = Fun2[Nat, Nat, Real]
		appendMeasure := appendedCoordinateMeasure(ctx)
		maps := coordinateTransforms(ctx)
		determinants := coordinateDeterminantLemmas(ctx)
		blocks := coordinateBlockAction(ctx, determinants, maps)
		aligned := alignedPivotMeasure(ctx, appendMeasure, maps, determinants, blocks)
		swaps := coordinateSwaps(ctx, determinants, maps)
		boxWeights := linearBoxWeights(ctx, maps, swaps, determinants, aligned)
		return ctx.Theorem(headline, func(
			arg *Argument,
			n *Expr[Nat],
			M *Expr[realMatrix],
			a *Expr[vector],
			matrixOver, nonsingular, padded Fact,
		) {
			absolute := arg.TermAs[Real]("|determinant(real_ring, n, M)|")
			linear := arg.TermAs[vectorMap]("«act»(n, M)")
			positive := arg.Have(
				"a nonsingular matrix has positive absolute determinant",
				"&0 < |determinant(real_ring, n, M)|",
				By(nonsingular, real_sgn_abs.AbsPosIffNonzero.At(arg.TermAs[Real]("determinant(real_ring, n, M)"))))
			linearWeight := arg.Have(
				"measure uniqueness gives the linear weight on every Borel event",
				Statement{
					Binders: "∀E:set(num → real).",
					Hypotheses: []string{
						"E ∈ «borel»(n)",
					},
					Conclusion: "«detWeight»(n, M) * product_lebesgue(n, preimage_on(«space»(n), «act»(n, M), E)) = " +
						"product_lebesgue(n, E)",
				},
				Derive(func(b *Argument) {
					E := b.FixAs[Set[vector]]("E")
					inBorel := b.Assume()
					b.Show(
						"extend the weighted box formula to the Borel event",
						ByArith(
							matrixOver,
							nonsingular,
							positive,
							At(boxWeights, n, M),
							inBorel,
							At(maps.linearMeasurable, n, M),
							At(maps.weightsFromBoxes, n, linear, absolute, E)))
				}))
			arg.Show(
				"the affine map is measurable and keeps the linear weight",
				SplitConj(
					Case(
						"an affine map of ℝⁿ is Borel measurable",
						By(matrixOver, padded, At(maps.affineMeasurable, n, M, a))),
					Case(
						"translation keeps the linear weight on Borel preimages",
						Derive(func(b *Argument) {
							E := b.FixAs[Set[vector]]("E")
							inBorel := b.Assume()
							b.Show(
								"compose the linear weight with the translation identity",
								By(matrixOver, padded, inBorel, linearWeight, At(maps.affineWeight, n, M, a, E, absolute)))
						}))))
		})
	}),
})}

// LinearChange — the linear change of variables for real integrands: for an
// invertible affine map x ↦ Mx + a of ℝⁿ and an integrable f, f(Mx + a) is
// integrable and |det M| times its integral is the integral of f. The affine
// map carries |det M| times Lebesgue measure to Lebesgue measure
// (AffinePreimageMeasure), and integrals transfer along such a map, the
// positive constant weight passing out of the integral.
var LinearChange = linearChangeThm{family.Add(registry.ProofEntry{
	Name: "LinearChange",
	Key:  "prop_717590430a754a71",
	Reading: "For an invertible affine map x ↦ Mx + a of ℝⁿ, an integrable f composed " +
		"with the map is integrable, and |det M| times its integral is the integral of f.",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀a:(num → real). ∀f:((num → real) → real).",
		Hypotheses: []string{
			"matrix_over(real_ring, n, M)",
			"determinant(real_ring, n, M) ≠ &0",
			"vec⟨n⟩(real_of_num(0), a)",
			"real_integrable({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
				"    borel_sets(euclidean_topology(n)), " +
				"    product_lebesgue(n), " +
				"    λx:(num → real). f(x))",
		},
		Conclusion: "real_integrable({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, M, x), a))) ∧ " +
			"|determinant(real_ring, n, M)| * " +
			"measure_integral({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, M, x), a))) = " +
			"measure_integral({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(x))",
		Abbrev: Abbrev{
			{Name: "scaledMeasure", Text: "λΩ:set(A). " +
				"λS:set(set(A)). " +
				"λμ:(set(A) → extended_nonneg_real). " +
				"λc:real. " +
				"    density_measure(Ω, S, μ, λx:A. extended_of_real(c))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type vector = Fun[Nat, Real]
		type vectorMap = Fun[vector, vector]
		type realMatrix = Fun2[Nat, Nat, Real]
		type vectorMeasure = Fun[Set[vector], ExtendedNonnegReal]
		weightedIntegral := positiveWeightedIntegral(ctx)
		return ctx.Theorem(headline, func(
			arg *Argument,
			n *Expr[Nat],
			M *Expr[realMatrix],
			a *Expr[vector],
			f *Expr[Fun[vector, Real]],
			matrixOver, nonsingular, padded, integrable Fact,
		) {
			space := arg.TermAs[Set[vector]]("{x:num → real | vec⟨n⟩(real_of_num(0), x)}")
			events := arg.TermAs[Set[Set[vector]]]("borel_sets(euclidean_topology(n))")
			measure := arg.TermAs[vectorMeasure]("product_lebesgue(n)")
			absolute := arg.TermAs[Real]("|determinant(real_ring, n, M)|")
			affine := arg.TermAs[vectorMap](
				"λx:(num → real). vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, M, x), a)")
			positive := arg.Have(
				"a nonsingular matrix has positive absolute determinant",
				"&0 < |determinant(real_ring, n, M)|",
				By(nonsingular, real_sgn_abs.AbsPosIffNonzero.At(arg.TermAs[Real]("determinant(real_ring, n, M)"))))
			arg.Show(
				"the affine map carries |det M| times Lebesgue measure to Lebesgue measure, so integrals transfer",
				By(
					product_coordinates.ProductLebesgueMeasureOn.At(n),
					matrixOver,
					nonsingular,
					padded,
					positive,
					integrable,
					At(AffinePreimageMeasure, n, M, a),
					At(ctx.AtTypeVars(weightedIntegral, TypeBinder.BindA[vector](), TypeBinder.BindB[vector]()),
						space, events, measure, space, events, measure, affine, absolute, f)))
		})
	}),
})}
