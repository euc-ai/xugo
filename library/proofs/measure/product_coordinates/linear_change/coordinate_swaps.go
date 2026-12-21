package linear_change

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
)

type coordinateSwapFacts struct {
	rowPivot, columnShape, columnWeight, columnAction, swapMeasure, swapLands *GoalStackNode
}

func coordinateSwaps(
	ctx *Script,
	determinantFacts coordinateDeterminantFacts,
	maps coordinateTransformFacts,
) coordinateSwapFacts {
	type vector = Fun[Nat, Real]
	type vectorMap = Fun[vector, vector]
	type realMatrix = Fun2[Nat, Nat, Real]
	type permutation = symmetric_group.Permutation[Nat]
	rowPivot := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀r:num.",
		Hypotheses: []string{
			"determinant(real_ring, n, M) ≠ &0",
			"r < n",
		},
		Conclusion: "∃j:num. j < n ∧ M(r, j) ≠ &0",
	}, func(a *Argument, n *Expr[Nat], M *Expr[realMatrix], r *Expr[Nat], nonsingular, rowActive Fact) {
		absent := a.SupposeNot()
		rowZero := a.Have(
			"every active entry of the row is zero",
			"∀j:num. j < n ⇒ M(r, j) = &0",
			By(absent))
		indices := a.TermAs[Set[Nat]]("«below»(n)")
		group := a.TermAs[Set[permutation]]("«groupBelow»(n)")
		term := a.TermAs[Fun[permutation, Real]]("«detTerm»(n, M)")
		row := a.Have(
			"the row index is in the active range",
			"r ∈ «below»(n)",
			BySets(rowActive))
		vanish := a.Have(
			"every Leibniz term meets the zero row",
			"∀p:permutation(num). p ∈ «groupBelow»(n) ⇒ «detTerm»(n, M, p) = &0",
			Derive(func(b *Argument) {
				p := b.FixAs[permutation]("p")
				inGroup := b.Assume()
				active := b.Have(
					"the factor from the zero row uses an active column",
					"permutation_map(p, r) ∈ «below»(n)",
					By(row, inGroup, symmetric_group.SymmetricGroupMapsInto.At(indices, p, r)))
				below := b.Have(
					"the column is below n",
					"permutation_map(p, r) < n",
					BySets(active))
				product := b.Have(
					"the product contains the zero entry from row r",
					"real_product(«below»(n), λi:num. M(i, permutation_map(p, i))) = &0",
					By(
						below,
						row,
						rowZero.At(b.TermAs[Nat]("permutation_map(p, r)")),
						num_segment.FiniteBelowStrict.At(n),
						real_product.ProductZero.At(
							indices, b.TermAs[Fun[Nat, Real]]("λi:num. M(i, permutation_map(p, i))"), r)))
				b.Show(
					"the signed term vanishes",
					product.Rw(),
					ByArith())
			}))
		zero := a.Have(
			"the Leibniz sum vanishes because every term is zero",
			"sum(«groupBelow»(n), «detTerm»(n, M)) = &0",
			By(vanish, real_sum.EqZero.At(group, term)))
		a.Show(
			"a zero row would make the determinant zero",
			By(nonsingular, zero, At(determinantFacts.leibniz, n, M)))
	})
	indexSwap := ctx.Lemma(Statement{
		Binders: "∀n r s:num.",
		Hypotheses: []string{
			"r < n",
			"s < n",
		},
		Conclusion: "(∀i:num. " +
			"    i ∈ «below»(n) ⇒ " +
			"    «swapIndex»(r, s, i) ∈ «below»(n) ∧ «swapIndex»(r, s, «swapIndex»(r, s, i)) = i) ∧ " +
			"(∀i:num. n ≤ i ⇒ «swapIndex»(r, s, i) = i)",
	}, func(a *Argument, n, r, s *Expr[Nat], rActive, sActive Fact) {
		indices := a.TermAs[Set[Nat]]("«below»(n)")
		swap := a.TermAs[permutation]("transposition(r, s)")
		parts := a.Have(
			"both swapped indices belong to the active range",
			"r ∈ «below»(n) ∧ s ∈ «below»(n)",
			BySets(rActive, sActive))
		support := a.Have(
			"the transposition is supported in the active range",
			"transposition(r, s) ∈ «groupBelow»(n)",
			By(parts, symmetric_group.TranspositionInSymmetricGroup.At(indices, r, s)))
		a.Show(
			"the transposition permutes active indices and fixes the tail",
			SplitConj(
				Case(
					"the active permutation is its own inverse",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						inRange := b.Assume()
						b.Show(
							"the swapped index is active and swapping again restores the index",
							By(
								inRange,
								support,
								symmetric_group.SymmetricGroupMapsInto.At(indices, swap, i),
								symmetric_group.MapCompose.At(swap, swap, i),
								symmetric_group.TranspositionSelfInverse.At(r, s),
								symmetric_group.MapIdentity.At(i)))
					})),
				Case(
					"coordinates outside the support are fixed",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						past := b.Assume()
						notBelow := b.Have(
							"the index is not below the dimension",
							"¬(i < n)",
							ByArith(past))
						outside := b.Have(
							"the index is outside the supported range",
							"i ∉ «below»(n)",
							BySets(notBelow))
						b.Show(
							"an index past the supported range is fixed",
							By(support, outside, symmetric_group.InSymmetricGroup.At(indices, swap)))
					}))))
	})
	swapLands := ctx.Lemma(Statement{
		Binders: "∀n r s:num. ∀x:(num → real).",
		Hypotheses: []string{
			"r < n",
			"s < n",
			"vec⟨n⟩(&0, x)",
		},
		Conclusion: "vec⟨n⟩(&0, «swapVector»(r, s, x))",
	}, func(a *Argument, n, r, s *Expr[Nat], x *Expr[vector], rActive, sActive, padded Fact) {
		swap := a.Conjuncts(
			GroupPremises(rActive, sActive, At(indexSwap, n, r, s)),
			"the swap permutes active indices",
			"the swap fixes the tail")
		tail := a.Unfolded(padded, vec_space.VecDef)
		a.Do(Unfold(vec_space.VecDef))
		i := a.FixAs[Nat]("i")
		past := a.Assume()
		a.Show(
			"fixing the tail preserves all its zero coordinates",
			By(Normalized, past, swap[1].At(i), tail.At(i)))
	})
	columnShape := ctx.Lemma(Statement{
		Binders: "∀n r s:num. ∀M:(num → num → real).",
		Hypotheses: []string{
			"r < n",
			"s < n",
			"matrix_over(real_ring, n, M)",
		},
		Conclusion: "matrix_over(real_ring, n, «swapColumns»(r, s, M))",
	}, func(a *Argument, n, r, s *Expr[Nat], M *Expr[realMatrix], rActive, sActive, matrixOver Fact) {
		swap := a.Conjuncts(
			GroupPremises(rActive, sActive, At(indexSwap, n, r, s)),
			"the column swap stays within the active range",
			"the column swap fixes the tail")
		old := a.Have(
			"the old matrix is zero outside its active block",
			"∀i j:num. n ≤ i ∨ n ≤ j ⇒ M(i, j) = &0",
			By(matrixOver, At(matrix.MatrixOverEntries.Read(real_ring.CommRingOn), n, M)))

		padded := a.Have(
			"swapping active columns preserves the matrix padding",
			"∀i j:num. n ≤ i ∨ n ≤ j ⇒ «swapColumns»(r, s, M, i, j) = &0",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				outside := b.Assume()
				b.Cases(b.Term("n ≤ i"))
				b.When(
					"an inactive row is entirely zero",
					func(c *Argument, row Fact) {
						c.Show(
							"the swapped column still lies in the zero row",
							By(row, old.At(i, c.TermAs[Nat]("«swapIndex»(r, s, j)"))))
					})
				b.Otherwise(
					"an inactive column is fixed",
					func(c *Argument, notRow Fact) {
						col := c.Have(
							"the column is outside the active block",
							"n ≤ j",
							By(outside, notRow))
						c.Show(
							"the fixed column still vanishes",
							By(Normalized, col, swap[1].At(j), old.At(i, j)))
					})
			}))
		a.Show(
			"the swapped real entries still form a padded matrix",
			By(
				padded,
				set_basic.InUniv,
				At(
					matrix.MatrixOverEntries.Read(real_ring.CommRingOn),
					n,
					a.TermAs[realMatrix]("«swapColumns»(r, s, M)"))))
	})
	columnWeight := ctx.Lemma(Statement{
		Binders: "∀n r s:num. ∀M:(num → num → real).",
		Hypotheses: []string{
			"matrix_over(real_ring, n, M)",
			"r < n",
			"s < n",
			"r ≠ s",
		},
		Conclusion: "|determinant(real_ring, n, «swapColumns»(r, s, M))| = |determinant(real_ring, n, M)|",
	}, func(
		a *Argument,
		n, r, s *Expr[Nat],
		M *Expr[realMatrix],
		matrixOver, rActive, sActive, distinct Fact,
	) {
		det := a.TermAs[Fun[realMatrix, Real]]("determinant(real_ring, n)")
		value := a.TermAs[Real]("determinant(real_ring, n, M)")
		sign := a.Have(
			"transposing the two distinct columns negates the determinant",
			"determinant(real_ring, n, «swapColumns»(r, s, M)) = -determinant(real_ring, n, M)",
			By(
				matrixOver,
				rActive,
				sActive,
				distinct,
				At(determinant.DeterminantAlternating.Read(real_ring.CommRingOn), n),
				At(determinant.AlternatingFormSwapColumns.Read(real_ring.CommRingOn), n, det, M, r, s)))
		a.Show(
			"the determinant has the same absolute value",
			By(sign, real_sgn_abs.AbsEven.At(value)))
	})
	columnAction := ctx.Lemma(Statement{
		Binders: "∀n r s:num. ∀M:(num → num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"r < n",
			"s < n",
		},
		Conclusion: "«act»(n, «swapColumns»(r, s, M), x) = «act»(n, M, «swapVector»(r, s, x))",
	}, func(
		a *Argument,
		n, r, s *Expr[Nat],
		M *Expr[realMatrix],
		x *Expr[vector],
		rActive, sActive Fact,
	) {
		indices := a.TermAs[Set[Nat]]("«below»(n)")
		swap := a.TermAs[Fun[Nat, Nat]]("«swapIndex»(r, s)")
		indexLaw := a.Conjuncts(
			GroupPremises(rActive, sActive, At(indexSwap, n, r, s)),
			"the active swap is involutive",
			"the swap fixes all inactive indices")
		a.Do(Funext())
		a.FixAs[Nat]("i")
		left := a.TermAs[Fun[Nat, Real]]("λj:num. M(i, «swapIndex»(r, s, j)) * x(j)")
		right := a.TermAs[Fun[Nat, Real]]("λj:num. M(i, j) * x(«swapIndex»(r, s, j))")
		reindex := a.Have(
			"reindexing the row term restores the original matrix column",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ∈ «below»(n)",
				},
				Conclusion: "«swapIndex»(r, s, j) ∈ «below»(n) ∧ " +
					"«swapIndex»(r, s, «swapIndex»(r, s, j)) = j ∧ " +
					"M(i, «swapIndex»(r, s, j)) * x(«swapIndex»(r, s, «swapIndex»(r, s, j))) = " +
					"M(i, «swapIndex»(r, s, j)) * x(j)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				active := b.Assume()
				b.Show(
					"swap of the index twice gives the starting coordinate",
					By(active, indexLaw[0].At(j)))
			}))
		a.Show(
			"reindex the matrix dot product by the coordinate transposition",
			Simp(Fwd(matrix.MatrixActDef), Fwd(euclidean.DotIsSum), Fwd(real_sum.RealSumDef)),
			By(
				indexLaw[0],
				reindex,
				At(monoidal.Reindex.Read(real_ring.MonoidalAdd), indices, indices, left, right, swap, swap)))
	})

	swappedBox := ctx.Lemma(Statement{
		Binders: "∀n r s:num. ∀l u:(num → real).",
		Hypotheses: []string{
			"r < n",
			"s < n",
		},
		Conclusion: "preimage_on(«space»(n), «swapVector»(r, s), euclidean_box⟨n⟩(l, u)) = " +
			"euclidean_box⟨n⟩(«swapVector»(r, s, l), «swapVector»(r, s, u))",
	}, func(a *Argument, n, r, s *Expr[Nat], l, u *Expr[vector], rActive, sActive Fact) {
		indexLaw := a.Conjuncts(
			GroupPremises(rActive, sActive, At(indexSwap, n, r, s)),
			"swapping active indices is an involution",
			"inactive indices are fixed")
		a.Do(Simp(Fwd(set_basic.Extension), Fwd(functions.PreimageOnDef), Fwd(euclidean_topology.BoxDef)))
		x := a.FixAs[vector]("x")
		a.Iff()
		a.Forward(
			"bounds of the swapped point give bounds with permuted corners",
			func(b *Argument, inPreimage Fact) {
				padded := b.Have(
					"the source point is padded",
					"vec⟨n⟩(&0, x)",
					BySets(inPreimage))
				bounds := b.Have(
					"the swapped point obeys the original box bounds",
					"∀i:num. i < n ⇒ l(i) ≤ x(«swapIndex»(r, s, i)) ∧ x(«swapIndex»(r, s, i)) < u(i)",
					BySets(inPreimage))
				permuted := b.Have(
					"each original coordinate obeys the corresponding permuted corner bounds",
					"∀i:num. i < n ⇒ l(«swapIndex»(r, s, i)) ≤ x(i) ∧ x(i) < u(«swapIndex»(r, s, i))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						inRange := c.Have(
							"the coordinate is active",
							"i ∈ «below»(n)",
							BySets(below))
						image := c.TermAs[Nat]("«swapIndex»(r, s, i)")
						undo := c.Conjuncts(
							GroupPremises(inRange, indexLaw[0].At(i)),
							"the swapped index stays in range",
							"the second swap returns the original index")
						active := c.Have(
							"the swapped index is active",
							"«swapIndex»(r, s, i) < n",
							BySets(undo[0]))
						c.Show(
							"read the box bounds at the swapped index",
							By(Normalized, active, undo[1], bounds.At(image)))
					}))
				b.Show(
					"the point is in the box with permuted corners",
					BySets(padded, permuted))
			})
		a.Backward(
			"the box with permuted corners maps to the original box",
			func(b *Argument, inPermuted Fact) {
				padded := b.Have(
					"the source point is padded",
					"vec⟨n⟩(&0, x)",
					BySets(inPermuted))
				shifted := b.Have(
					"the swapped point is also padded",
					"vec⟨n⟩(&0, «swapVector»(r, s, x))",
					By(rActive, sActive, padded, At(swapLands, n, r, s, x)))
				bounds := b.Have(
					"the point satisfies the permuted corner bounds",
					"∀i:num. i < n ⇒ l(«swapIndex»(r, s, i)) ≤ x(i) ∧ x(i) < u(«swapIndex»(r, s, i))",
					BySets(inPermuted))
				original := b.Have(
					"the swapped point satisfies the original bounds",
					"∀i:num. i < n ⇒ l(i) ≤ x(«swapIndex»(r, s, i)) ∧ x(«swapIndex»(r, s, i)) < u(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						inRange := c.Have(
							"the coordinate is active",
							"i ∈ «below»(n)",
							BySets(below))
						image := c.TermAs[Nat]("«swapIndex»(r, s, i)")
						undo := c.Conjuncts(
							GroupPremises(inRange, indexLaw[0].At(i)),
							"the swapped index stays in range",
							"the second swap returns the original index")
						active := c.Have(
							"the swapped coordinate is active",
							"«swapIndex»(r, s, i) < n",
							BySets(undo[0]))
						c.Show(
							"the permuted bounds at the swapped coordinate are the original bounds",
							By(Normalized, active, undo[1], bounds.At(image)))
					}))
				b.Show(
					"the swapped point lies in the original box",
					BySets(padded, shifted, original))
			})
	})
	swapMeasure := ctx.Lemma(Statement{
		Binders: "∀n r s:num. ∀E:set(num → real).",
		Hypotheses: []string{
			"r < n",
			"s < n",
			"E ∈ «borel»(n)",
		},
		Conclusion: "product_lebesgue(n, preimage_on(«space»(n), «swapVector»(r, s), E)) = " +
			"product_lebesgue(n, E)",
	}, func(a *Argument, n, r, s *Expr[Nat], E *Expr[Set[vector]], rActive, sActive, inBorel Fact) {
		indices := a.TermAs[Set[Nat]]("«below»(n)")
		index := a.TermAs[Fun[Nat, Nat]]("«swapIndex»(r, s)")
		space := a.TermAs[Set[vector]]("«space»(n)")
		borel := a.TermAs[Set[Set[vector]]]("«borel»(n)")
		swap := a.TermAs[vectorMap]("«swapVector»(r, s)")
		indexLaw := a.Conjuncts(
			GroupPremises(rActive, sActive, At(indexSwap, n, r, s)),
			"swapping active indices is an involution",
			"inactive indices are fixed")
		lands := a.Have(
			"swapping two active coordinates preserves the carrier",
			"image(«swapVector»(r, s), «space»(n)) ⊆ «space»(n)",
			Simp(Fwd(set_image.ImageSubsetIff)),
			Derive(func(b *Argument) {
				x := b.FixAs[vector]("x")
				inSpace := b.Assume()
				padded := b.Have(
					"a point of the coordinate space is padded",
					"vec⟨n⟩(&0, x)",
					BySets(inSpace))
				b.Show(
					"the swapped point remains padded",
					BySets(rActive, sActive, padded, At(swapLands, n, r, s, x)))
			}))
		boxPreimages := a.Have(
			"the preimage of every box is a Borel box",
			"∀l u:(num → real). "+
				"    preimage_on(«space»(n), «swapVector»(r, s), euclidean_box⟨n⟩(l, u)) ∈ «borel»(n)",
			Derive(func(b *Argument) {
				l, u := b.FixAs[vector]("l"), b.FixAs[vector]("u")
				b.Show(
					"the permuted corners define a Borel box",
					By(
						rActive,
						sActive,
						At(swappedBox, n, r, s, l, u),
						At(product_coordinates.BoxBorel,
							n, b.TermAs[vector]("«swapVector»(r, s, l)"), b.TermAs[vector]("«swapVector»(r, s, u)"))))
			}))
		measurable := a.Have(
			"the swap is measurable on the coordinate Borel sets",
			"measurable_map(«space»(n), «borel»(n), «space»(n), «borel»(n), «swapVector»(r, s))",
			By(
				lands,
				boxPreimages,
				product_coordinates.BorelSetsSigmaAlgebra.At(n),
				product_coordinates.BoxMeasurableMap.At(n, space, borel, swap)))
		volumes := a.Have(
			"each box preimage has the original box volume",
			Statement{
				Binders: "∀l u:(num → real).",
				Hypotheses: []string{
					"∀i:num. i < n ⇒ l(i) ≤ u(i)",
				},
				Conclusion: "product_lebesgue(n, " +
					"    preimage_on(«space»(n), «swapVector»(r, s), euclidean_box⟨n⟩(l, u))) = " +
					"extended_of_real(«volume»(n, l, u))",
			},
			Derive(func(b *Argument) {
				l, u := b.FixAs[vector]("l"), b.FixAs[vector]("u")
				ordered := b.Assume()
				permOrdered := b.Have(
					"the reordered sides have ordered corners",
					"∀i:num. i < n ⇒ l(«swapIndex»(r, s, i)) ≤ u(«swapIndex»(r, s, i))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						active := c.Have(
							"the index is active",
							"i ∈ «below»(n)",
							BySets(below))
						facts := c.Conjuncts(
							GroupPremises(active, indexLaw[0].At(i)),
							"the swapped index is active",
							"the swap is an involution")
						activeImage := c.Have(
							"the swapped index is below n",
							"«swapIndex»(r, s, i) < n",
							BySets(facts[0]))
						c.Show(
							"use order of the corresponding original corners",
							By(activeImage, ordered.At(c.TermAs[Nat]("«swapIndex»(r, s, i)"))))
					}))
				old := b.TermAs[Fun[Nat, Real]]("λi:num. u(i) - l(i)")
				reordered := b.TermAs[Fun[Nat, Real]]("λi:num. u(«swapIndex»(r, s, i)) - l(«swapIndex»(r, s, i))")
				// Reindex reads its guard as the summand equation at the permuted index,
				// an identity here, stated beside the bijectivity of the swap it comes with.
				reindex := b.Have(
					"the reordered side at i is the old side at its swapped index",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i ∈ «below»(n)",
						},
						Conclusion: "«swapIndex»(r, s, i) ∈ «below»(n) ∧ " +
							"«swapIndex»(r, s, «swapIndex»(r, s, i)) = i ∧ " +
							"u(«swapIndex»(r, s, i)) - l(«swapIndex»(r, s, i)) = " +
							"u(«swapIndex»(r, s, i)) - l(«swapIndex»(r, s, i))",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						active := c.Assume()
						c.Show(
							"the swap permutes the sides bijectively",
							By(active, indexLaw[0].At(i)))
					}))
				volume := b.Have(
					"reindexing the finite product preserves the volume",
					"«volume»(n, «swapVector»(r, s, l), «swapVector»(r, s, u)) = «volume»(n, l, u)",
					Simp(Fwd(real_product.RealProductDef)),
					By(
						indexLaw[0],
						reindex,
						At(monoidal.Reindex.Read(real_ring.MonoidalMul), indices, indices, reordered, old, index, index)))
				permL := b.TermAs[vector]("«swapVector»(r, s, l)")
				permU := b.TermAs[vector]("«swapVector»(r, s, u)")
				b.Show(
					"the preimage box has the unchanged product of side lengths",
					By(
						rActive,
						sActive,
						permOrdered,
						volume,
						At(swappedBox, n, r, s, l, u),
						At(product_coordinates.BoxMeasure, n, permL, permU)))
			}))
		a.Show(
			"the box identity extends to the mass of all Borel events",
			By(measurable, volumes, inBorel, At(maps.massFromBoxes, n, swap, E)))
	})
	return coordinateSwapFacts{
		rowPivot:     rowPivot,
		columnShape:  columnShape,
		columnWeight: columnWeight,
		columnAction: columnAction,
		swapMeasure:  swapMeasure,
		swapLands:    swapLands,
	}
}
