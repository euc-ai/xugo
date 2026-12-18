package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
)

type coordinateBlockFacts struct {
	upperShape, upperAction, factoredAction, vectorShift *GoalStackNode
}

func coordinateBlockAction(
	ctx *Script,
	determinantFacts coordinateDeterminantFacts,
	maps coordinateTransformFacts,
) coordinateBlockFacts {
	type vector = Fun[Nat, Real]
	type realMatrix = Fun2[Nat, Nat, Real]
	appendedAction := ctx.Lemma(
		"∀n:num. ∀M:(num → num → real). ∀y:(num → real). ∀t:real. ∀i:num. "+
			"    «act»(suc(n), M, «append»(n, y, t), i) = «blockRow»(n, M, i, y) + M(i, n) * t",
		func(a *Argument, n *Expr[Nat], M *Expr[realMatrix], y *Expr[vector], t *Expr[Real], i *Expr[Nat]) {
			indices := a.TermAs[Set[Nat]]("«below»(n)")
			appended := a.TermAs[Fun[Nat, Real]]("λj:num. M(i, j) * «append»(n, y, t, j)")
			row := a.TermAs[Fun[Nat, Real]]("λj:num. M(i, j) * y(j)")
			early := a.Have(
				"the earlier coordinates of the appended vector agree with the shorter vector",
				"∀j:num. j ∈ «below»(n) ⇒ M(i, j) * «append»(n, y, t, j) = M(i, j) * y(j)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					inRange := b.Assume()
					below := b.Have(
						"the index lies before the last coordinate",
						"j < n",
						BySets(inRange))
					b.Show(
						"the append leaves this coordinate unchanged",
						ByArith(below))
				}))
			shortSum := a.Have(
				"the preceding contributions sum to the shorter row action",
				"sum(«below»(n), λj:num. M(i, j) * «append»(n, y, t, j)) = «blockRow»(n, M, i, y)",
				By(early, real_sum.Congruence.At(indices, appended, row)))
			a.Show(
				"separate the last coordinate from the dot product",
				Simp(Fwd(matrix.MatrixActDef), Fwd(euclidean.DotIsSum)),
				ByArith(shortSum, real_sum.BelowClauses.At(appended)))
		})
	rowSchur := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀M:(num → num → real). ∀y:(num → real). ∀i:num.",
		Hypotheses: []string{"i < n"},
		Conclusion: "«act»(n, «schurBlock»(n, M), y, i) = " +
			"«blockRow»(n, M, i, y) - «pivotRatio»(n, M, i) * «blockRow»(n, M, n, y)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		M *Expr[realMatrix],
		y *Expr[vector],
		i *Expr[Nat],
		active Fact,
	) {
		indices := a.TermAs[Set[Nat]]("«below»(n)")
		ratioNeg := a.TermAs[Real]("-«pivotRatio»(n, M, i)")
		old := a.TermAs[Fun[Nat, Real]]("λj:num. M(i, j) * y(j)")
		bottom := a.TermAs[Fun[Nat, Real]]("λj:num. M(n, j) * y(j)")
		correction := a.TermAs[Fun[Nat, Real]]("λj:num. -«pivotRatio»(n, M, i) * (M(n, j) * y(j))")
		newRow := a.TermAs[Fun[Nat, Real]]("λj:num. «schurBlock»(n, M, i, j) * y(j)")
		sumRow := a.TermAs[Fun[Nat, Real]](
			"λj:num. M(i, j) * y(j) + -«pivotRatio»(n, M, i) * (M(n, j) * y(j))")
		pointwise := a.Have(
			"the Schur entry subtracts the pivot ratio times the last row entry",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ∈ «below»(n)",
				},
				Conclusion: "«schurBlock»(n, M, i, j) * y(j) = " +
					"M(i, j) * y(j) + -«pivotRatio»(n, M, i) * (M(n, j) * y(j))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				inRange := b.Assume()
				below := b.Have(
					"the column is in the shorter matrix",
					"j < n",
					BySets(inRange))
				b.Show(
					"distribute the entry's correction across the coordinate",
					ByArith(active, below))
			}))
		finite := a.Have(
			"the shorter action has finitely many terms",
			"finite(«below»(n))",
			By(num_segment.FiniteBelowStrict.At(n)))
		a.Show(
			"linearity of the finite sum separates the two row actions",
			Simp(Fwd(matrix.MatrixActDef), Fwd(euclidean.DotIsSum)),
			ByArith(
				pointwise,
				finite,
				real_sum.Congruence.At(indices, newRow, sumRow),
				real_sum.Add.At(old, correction, indices),
				real_sum.ScalarLeft.At(ratioNeg, bottom, indices)))
	})
	upperShape := ctx.Lemma("∀n:num. ∀M:(num → num → real). "+
		"    matrix_over(real_ring, suc(n), «blockUpper»(n, M))",
		func(a *Argument, n *Expr[Nat], M *Expr[realMatrix]) {
			upper := a.TermAs[realMatrix]("«blockUpper»(n, M)")
			next := a.TermAs[Nat]("suc(n)")
			padded := a.Have(
				"the upper matrix is zero past the last coordinate",
				"∀i j:num. suc(n) ≤ i ∨ suc(n) ≤ j ⇒ «blockUpper»(n, M, i, j) = &0",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					outside := b.Assume()
					b.Show(
						"an inactive index gives the zero entry",
						ByArith(outside))
				}))
			a.Show(
				"the upper action is represented by a padded real matrix",
				By(padded, set_basic.InUniv, At(matrix.MatrixOverEntries.Read(real_ring.CommRingOn), next, upper)))
		})
	vectorShift := ctx.Lemma("∀n:num. ∀M:(num → num → real). ∀t:real. "+
		"    vec⟨n⟩(&0, «blockShift»(n, M, t))",
		func(a *Argument, n *Expr[Nat], M *Expr[realMatrix], t *Expr[Real]) {
			a.Do(Unfold(vec_space.VecDef))
			a.FixAs[Nat]("i")
			tail := a.Assume()
			a.Show(
				"the short block shift has no tail",
				ByArith(tail))
		})
	upperAction := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀M:(num → num → real). ∀y:(num → real). ∀t:real.",
		Hypotheses: []string{"matrix_over(real_ring, n, «schurBlock»(n, M))"},
		Conclusion: "«act»(suc(n), «blockUpper»(n, M), «append»(n, y, t)) = " +
			"«append»(n, «fibreVector»(n, M, t, y), t)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		M *Expr[realMatrix],
		y *Expr[vector],
		t *Expr[Real],
		shape Fact,
	) {
		upper := a.TermAs[realMatrix]("«blockUpper»(n, M)")
		smaller := a.TermAs[realMatrix]("«schurBlock»(n, M)")
		indices := a.TermAs[Set[Nat]]("«below»(n)")
		a.Do(Funext())
		i := a.FixAs[Nat]("i")
		newRow := a.TermAs[Fun[Nat, Real]]("λj:num. «blockUpper»(n, M, i, j) * y(j)")
		shortRow := a.TermAs[Fun[Nat, Real]]("λj:num. «schurBlock»(n, M, i, j) * y(j)")
		entries := a.Have(
			"the lower-numbered columns agree with the Schur block",
			"∀j:num. j ∈ «below»(n) ⇒ «blockUpper»(n, M, i, j) * y(j) = «schurBlock»(n, M, i, j) * y(j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				inRange := b.Assume()
				below := b.Have(
					"j is an active column of the Schur block",
					"j < n",
					BySets(inRange))
				b.Show(
					"the two entries agree, including on the padded rows",
					ByArith(below))
			}))
		equalSums := a.Have(
			"their earlier contributions have the same sum",
			"«blockRow»(n, «blockUpper»(n, M), i, y) = «act»(n, «schurBlock»(n, M), y, i)",
			Simp(Fwd(matrix.MatrixActDef), Fwd(euclidean.DotIsSum)),
			By(entries, real_sum.Congruence.At(indices, newRow, shortRow)))
		action := At(appendedAction, n, upper, y, t, i)
		a.Cases(a.Term("i = n"))
		a.When(
			"the final coordinate is retained",
			func(b *Argument, last Fact) {
				zero := b.Have(
					"the short block has zero value in the final coordinate",
					"«act»(n, «schurBlock»(n, M), y, i) = &0",
					ByArith(
						shape,
						last,
						At(maps.matrixLands, n, smaller, y),
						At(
							vec_space.VecDef.Inst[Real](),
							n,
							b.TermAs[vector]("«act»(n, «schurBlock»(n, M), y)"),
							b.TermAs[Real]("&0"))))
				b.Show(
					"the last matrix entry multiplies the retained scalar by one",
					ByArith(last, zero, action, equalSums))
			})
		a.Otherwise(
			"the shorter vector gains the last-column shift",
			func(b *Argument, earlier Fact) {
				b.Show(
					"the last-column term is the shift in the vector fibre",
					ByArith(earlier, action, equalSums, vec_space.VecAddDef))
			})
	})
	factored := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀y:(num → real). ∀t:real.",
		Hypotheses: []string{
			"matrix_over(real_ring, suc(n), M)",
			"M(n, n) ≠ &0",
		},
		Conclusion: "«act»(suc(n), M, «append»(n, y, t)) = " +
			"«append»(n, «fibreVector»(n, M, «blockScalar»(n, M, y, t), y), «blockScalar»(n, M, y, t))",
	}, func(
		a *Argument,
		n *Expr[Nat],
		M *Expr[realMatrix],
		y *Expr[vector],
		t *Expr[Real],
		shape, nonzero Fact,
	) {
		next := a.TermAs[Nat]("suc(n)")
		smaller := a.TermAs[realMatrix]("«schurBlock»(n, M)")
		pivot := a.TermAs[Real]("M(n, n)")
		inverse := a.TermAs[Real]("real_inv(M(n, n))")
		appended := a.TermAs[vector]("«append»(n, y, t)")
		short := a.TermAs[vector]("«act»(n, «schurBlock»(n, M), y)")
		full := a.TermAs[vector]("«act»(suc(n), M, «append»(n, y, t))")
		inverseLaw := a.Have(
			"the reciprocal cancels the pivot on the left",
			"real_inv(M(n, n)) * M(n, n) = &1",
			By(nonzero, real_construction.MulLeftInverse.At(pivot)))
		a.Do(Funext())
		i := a.FixAs[Nat]("i")
		row := At(appendedAction, n, M, y, t, i)
		a.Cases(a.Term("i < n"))
		a.When(
			"a leading coordinate is independent of the eliminated cross term",
			func(b *Argument, active Fact) {
				ratio := b.TermAs[Real]("«pivotRatio»(n, M, i)")
				column := b.TermAs[Real]("M(i, n)")
				restored := b.Have(
					"multiplying the pivot ratio by the pivot restores the last column",
					"«pivotRatio»(n, M, i) * M(n, n) = M(i, n)",
					By(
						inverseLaw,
						real_construction.MulAssoc.At(column, inverse, pivot),
						real_ring.MulRightId.At(column)))
				scaled := b.Have(
					"the ratio times the pivot contribution restores its original scalar term",
					"«pivotRatio»(n, M, i) * (M(n, n) * t) = M(i, n) * t",
					By(restored, real_construction.MulAssoc.At(ratio, pivot, t)))
				shift := b.Have(
					"the vector shift restores the scalar term and the removed last-row term",
					"«pivotRatio»(n, M, i) * «blockScalar»(n, M, y, t) = "+
						"M(i, n) * t + «pivotRatio»(n, M, i) * «blockRow»(n, M, n, y)",
					ByArith(scaled))
				b.Show(
					"the Schur correction cancels against the restored cross term",
					ByArith(active, row, shift, At(rowSchur, n, M, y, i), vec_space.VecAddDef))
			})
		a.Otherwise(
			"only the pivot coordinate can remain outside the shorter range",
			func(b *Argument, outside Fact) {
				b.Cases(b.Term("i = n"))
				b.When(
					"the last row is exactly the scalar affine change",
					func(c *Argument, last Fact) {
						c.Show(
							"read the last coordinate of the original action",
							ByArith(last, row))
					})
				b.Otherwise(
					"a coordinate past the appended scalar vanishes",
					func(c *Argument, later Fact) {
						shortShape := c.Have(
							"the Schur block is a matrix on the shorter carrier",
							"matrix_over(real_ring, n, «schurBlock»(n, M))",
							By(shape, nonzero, At(determinantFacts.determinantSchur, n, M)))
						upperZero := c.Have(
							"the shorter action vanishes past n",
							"«act»(n, «schurBlock»(n, M), y, i) = &0",
							ByArith(
								outside,
								shortShape,
								At(maps.matrixLands, n, smaller, y),
								At(vec_space.VecDef.Inst[Real](), n, short, c.TermAs[Real]("&0"))))
						lowerZero := c.Have(
							"the full action vanishes past the appended coordinate",
							"«act»(suc(n), M, «append»(n, y, t), i) = &0",
							ByArith(
								outside,
								later,
								shape,
								At(maps.matrixLands, next, M, appended),
								At(vec_space.VecDef.Inst[Real](), next, full, c.TermAs[Real]("&0"))))
						c.Show(
							"the factorized action has the same zero tail",
							ByArith(outside, later, upperZero, lowerZero, vec_space.VecAddDef))
					})
			})
	})
	return coordinateBlockFacts{
		upperShape:     upperShape,
		upperAction:    upperAction,
		factoredAction: factored,
		vectorShift:    vectorShift,
	}
}
