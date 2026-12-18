// row_operations.go — the determinant under the elementary row operations:
// adding a multiple of one row to another, scaling a row, and the two-row
// change that writes a pair of rows x + a·y, x + b·y in terms of x and y.

package determinant

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// DeterminantRowAddition — adding t times row j to a different row i leaves
// the determinant unchanged: in the transpose the sum splits by column
// multilinearity, and the added part is a multiple of a matrix with two equal
// columns.
var DeterminantRowAddition = determinantRowAdditionThm{family.Add(registry.ProofEntry{
	Name: "DeterminantRowAddition",
	Key:  "prop_61ead8c95488f97c",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n i j:num. ∀U V:(num → num → A). ∀t:A.",
		Hypotheses: []string{
			"matrix_over(R, n, U)",
			"matrix_over(R, n, V)",
			"i < n",
			"j < n",
			"i ≠ j",
			"t ∈ R.carrier",
			"∀r s:num. r < n ∧ s < n ⇒ V(r, s) = COND(r = i, U(r, s) + t * U(j, s), U(r, s))",
		},
		Conclusion: "determinant(R, n, V) = determinant(R, n, U)",
		Abbrev: Abbrev{
			{Name: "scaled", Text: "fun_smul(R.mul, t, U(j))"},
			{Name: "sumrow", Text: "fun_add(R.add, U(i), «scaled»)"},
			{Name: "replace", Text: "λw:(num → A). matrix_replace_column(R, n, transpose(U), i, w)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n, i, j *Expr[Nat],
		U *Arrow[Nat, Fun[Nat, A]],
		V *Arrow2[Nat, Nat, A],
		t *Expr[A],
		h Fact,
	) {
		transposed := a.TermAs[Fun2[Nat, Nat, A]]("transpose(U)")
		transposeOver := a.Have(
			"the transpose of U is over the ring",
			"matrix_over(R, n, transpose(U))",
			Simp(Fwd(matrix.MatrixOverEntries.Read(R)), Fwd(matrix.TransposeDef)),
			By(h, At(matrix.MatrixOverEntries.Read(R), n, U)))
		originalRow := a.Have(
			"row i belongs to the coordinate module",
			"U(i) ∈ free_module_record(R, {k:num | k < n}).carrier",
			Simp(Fwd(matrix.CoordinateVectorMember)),
			By(h, At(matrix.MatrixOverEntries.Read(R), n, U)))
		addedRow := a.Have(
			"row j belongs to the coordinate module",
			"U(j) ∈ free_module_record(R, {k:num | k < n}).carrier",
			Simp(Fwd(matrix.CoordinateVectorMember)),
			By(h, At(matrix.MatrixOverEntries.Read(R), n, U)))
		restore := a.Have(
			"replacing the original row by itself restores the transpose",
			"«replace»(U(i)) = transpose(U)",
			Funext(),
			Simp(Fwd(matrix.ColumnReplaceDef), Fwd(matrix.TransposeDef)),
			By(h, At(matrix.MatrixOverEntries.Read(R), n, U), nat_order.NotLessThan))
		copyOver := a.Have(
			"copying row j keeps the replacement over the ring",
			"matrix_over(R, n, «replace»(U(j)))",
			By(
				addedRow,
				transposeOver,
				At(
					matrix.ReplaceColumnMatrixOver.Inst[A](),
					a.TermAs[RingOps[A]]("R"),
					n,
					transposed,
					i,
					a.TermAs[Fun[Nat, A]]("U(j)"))))
		copies := a.Have(
			"the copied column agrees with the column it came from",
			"transpose(«replace»(U(j)), i) = transpose(«replace»(U(j)), j)",
			Funext(),
			Simp(Fwd(matrix.TransposeDef), Fwd(matrix.ColumnReplaceDef)),
			By(h))
		copyDet := a.Have(
			"the determinant with this duplicate column vanishes",
			"determinant(R, n, «replace»(U(j))) = R.zero",
			By(
				h,
				copyOver,
				copies,
				At(
					DeterminantEqualColumns.Read(R),
					n,
					a.TermAs[Fun2[Nat, Nat, A]]("«replace»(U(j))"),
					i,
					j)))
		scaledIn := a.Have(
			"the scaled row is a coordinate vector",
			"«scaled» ∈ free_module_record(R, {k:num | k < n}).carrier",
			Simp(Fwd(matrix.CoordinateVectorMember), Fwd(function_module.FunSmulDef)),
			By(
				comm_ring.MulIn.Read(R),
				comm_ring.MulRightZeroOn.Read(R),
				h,
				At(matrix.MatrixOverEntries.Read(R), n, U)))
		laws := a.Conjuncts(
			a.Unfolded(DeterminantColumnMultilinear.Read(R).At(n), ColumnMultilinearDef),
			"the determinant takes its values in the ring",
			"is additive in each column",
			"and homogeneous in each column")
		scaledDet := a.Have(
			"the scaled copy still contributes zero determinant",
			"determinant(R, n, «replace»(«scaled»)) = R.zero",
			By(
				At(comm_ring.MulRightZeroOn.Read(R), t),
				h,
				transposeOver,
				addedRow,
				copyDet,
				At(laws[2], transposed, i, a.TermAs[Fun[Nat, A]]("U(j)"), t)))
		sumDet := a.Have(
			"adding the scaled row leaves the determinant unchanged",
			"determinant(R, n, «replace»(«sumrow»)) = determinant(R, n, transpose(U))",
			ByArith(
				h,
				originalRow,
				scaledIn,
				At(laws[1], transposed, i, a.TermAs[Fun[Nat, A]]("U(i)"), a.TermAs[Fun[Nat, A]]("«scaled»")),
				restore,
				scaledDet,
				transposeOver,
				At(DeterminantInCarrier.Read(R), n, transposed)))
		replaced := a.Have(
			"the transpose of V is precisely this column replacement",
			"transpose(V) = «replace»(«sumrow»)",
			Funext(),
			Simp(
				Fwd(matrix.TransposeDef),
				Fwd(matrix.ColumnReplaceDef),
				Fwd(function_module.FunAddDef),
				Fwd(function_module.FunSmulDef)),
			By(h, At(matrix.MatrixOverEntries.Read(R), n, V), nat_order.NotLessThan))
		a.Show(
			"transpose back to obtain the row addition law",
			By(
				h,
				sumDet,
				replaced,
				At(DeterminantTranspose.Read(R), n, V),
				At(DeterminantTranspose.Read(R), n, U)))
	}),
})}

// DeterminantRowScale — multiplying row i by t multiplies the determinant by
// t: in the transpose it is column i that is scaled, and the determinant is
// homogeneous in each column.
var DeterminantRowScale = determinantRowScaleThm{family.Add(registry.ProofEntry{
	Name: "DeterminantRowScale",
	Key:  "prop_392ce130855bf42",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n i:num. ∀U V:(num → num → A). ∀t:A.",
		Hypotheses: []string{
			"matrix_over(R, n, U)",
			"matrix_over(R, n, V)",
			"i < n",
			"t ∈ R.carrier",
			"∀r s:num. r < n ∧ s < n ⇒ V(r, s) = COND(r = i, t * U(r, s), U(r, s))",
		},
		Conclusion: "determinant(R, n, V) = t * determinant(R, n, U)",
		Abbrev: Abbrev{
			{Name: "replace", Text: "λw:(num → A). matrix_replace_column(R, n, transpose(U), i, w)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n, i *Expr[Nat],
		U *Arrow[Nat, Fun[Nat, A]],
		V *Arrow2[Nat, Nat, A],
		t *Expr[A],
		h Fact,
	) {
		transposed := a.TermAs[Fun2[Nat, Nat, A]]("transpose(U)")
		transposeOver := a.Have(
			"the transpose of U is over the ring",
			"matrix_over(R, n, transpose(U))",
			Simp(Fwd(matrix.MatrixOverEntries.Read(R)), Fwd(matrix.TransposeDef)),
			By(h, At(matrix.MatrixOverEntries.Read(R), n, U)))
		row := a.Have(
			"row i belongs to the coordinate module",
			"U(i) ∈ free_module_record(R, {k:num | k < n}).carrier",
			Simp(Fwd(matrix.CoordinateVectorMember)),
			By(h, At(matrix.MatrixOverEntries.Read(R), n, U)))
		restore := a.Have(
			"replacing row i by itself restores the transpose",
			"«replace»(U(i)) = transpose(U)",
			Funext(),
			Simp(Fwd(matrix.ColumnReplaceDef), Fwd(matrix.TransposeDef)),
			By(h, At(matrix.MatrixOverEntries.Read(R), n, U), nat_order.NotLessThan))
		laws := a.Conjuncts(
			a.Unfolded(DeterminantColumnMultilinear.Read(R).At(n), ColumnMultilinearDef),
			"the determinant takes its values in the ring",
			"is additive in each column",
			"and homogeneous in each column")
		scaledDet := a.Have(
			"scaling column i of the transpose scales its determinant",
			"determinant(R, n, «replace»(fun_smul(R.mul, t, U(i)))) = t * determinant(R, n, transpose(U))",
			By(h, transposeOver, row, restore, At(laws[2], transposed, i, a.TermAs[Fun[Nat, A]]("U(i)"), t)))
		replaced := a.Have(
			"the transpose of V is that column replacement",
			"transpose(V) = «replace»(fun_smul(R.mul, t, U(i)))",
			Funext(),
			Simp(Fwd(matrix.TransposeDef), Fwd(matrix.ColumnReplaceDef), Fwd(function_module.FunSmulDef)),
			By(h, At(matrix.MatrixOverEntries.Read(R), n, V), nat_order.NotLessThan))
		a.Show(
			"transpose back to obtain the row scaling law",
			By(
				h,
				scaledDet,
				replaced,
				At(DeterminantTranspose.Read(R), n, V),
				At(DeterminantTranspose.Read(R), n, U)))
	}),
})}

// DeterminantRowPair — replacing two adjacent rows x, y by x + s·y and
// x + t·y multiplies the determinant by t − s. Three elementary steps do it:
// add s·y to row r, scale row r + 1 by t − s, then add row r to row r + 1.
var DeterminantRowPair = determinantRowPairThm{family.Add(registry.ProofEntry{
	Name: "DeterminantRowPair",
	Key:  "prop_fefdcf5ebe97bfa5",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n r:num. ∀P Q:(num → num → A). ∀s t:A.",
		Hypotheses: []string{
			"matrix_over(R, n, P)",
			"matrix_over(R, n, Q)",
			"r + 1 < n",
			"s ∈ R.carrier",
			"t ∈ R.carrier",
			"∀i j:num. " +
				"    i < n ∧ j < n ⇒ " +
				"    P(i, j) = " +
				"    COND(i = r, Q(r, j) + s * Q(r + 1, j), COND(i = r + 1, Q(r, j) + t * Q(r + 1, j), Q(i, j)))",
		},
		Conclusion: "determinant(R, n, P) = (t - s) * determinant(R, n, Q)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n, r *Expr[Nat],
		P, Q *Arrow2[Nat, Nat, A],
		s, t *Expr[A],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"P is a matrix over R",
			"so is Q",
			"r + 1 lies below n",
			"s lies in R",
			"t lies in R",
			"P's rows r and r + 1 are Q's combined, its other rows Q's")
		pOver, qOver, below, sIn, tIn, rows := parts[0], parts[1], parts[2], parts[3], parts[4], parts[5]
		entries := a.Have(
			"every entry of Q lies in R",
			"∀i j:num. Q(i, j) ∈ R.carrier",
			By(qOver, matrix.MatrixOverEntries.Read(R).At(n, Q)))
		distinct := a.Have(
			"r lies below n, and r and r + 1 are distinct rows",
			"r < n ∧ r ≠ r + 1 ∧ r + 1 ≠ r",
			ByArith(below))
		next := a.TermAs[Nat]("r + 1")

		// Step one: add a times row r + 1 to row r.
		Q1, q1Def := a.LetAs[Fun2[Nat, Nat, A]](
			"Q₁",
			"λi j:num. COND(i < n ∧ j < n, COND(i = r, Q(i, j) + s * Q(r + 1, j), Q(i, j)), R.zero)")
		rowsIn1 := a.Have(
			"the entries of Q with s times row r + 1 added to row r lie in R",
			"∀i j:num. i < n ∧ j < n ⇒ COND(i = r, Q(i, j) + s * Q(r + 1, j), Q(i, j)) ∈ R.carrier",
			By(entries, sIn, comm_ring.AddIn.Read(R), comm_ring.MulIn.Read(R)))
		q1Over := a.Have(
			"Q₁ is s matrix over R",
			"matrix_over(R, n, Q₁)",
			By(
				q1Def,
				rowsIn1,
				MatrixOverTruncation.Read(R).At(
					n, a.TermAs[Fun2[Nat, Nat, A]]("λi j:num. COND(i = r, Q(i, j) + s * Q(r + 1, j), Q(i, j))"))))
		first := a.Have(
			"adding s times row r + 1 to row r keeps the determinant",
			"determinant(R, n, Q₁) = determinant(R, n, Q)",
			By(
				below,
				distinct,
				qOver,
				q1Over,
				q1Def,
				DeterminantRowAddition.Read(R).At(n, r, next, Q, Q1, a.MemberOf[on.R](s, sIn))))

		// Step two: scale row r + 1 by b − a.
		Q2, q2Def := a.LetAs[Fun2[Nat, Nat, A]](
			"Q₂",
			"λi j:num. COND(i < n ∧ j < n, COND(i = r + 1, (t - s) * Q₁(i, j), Q₁(i, j)), R.zero)")
		differenceIn := a.Have(
			"t − s lies in R",
			"t - s ∈ R.carrier",
			By(sIn, tIn, comm_ring.SubIn.Read(R)))
		q1Entries := a.Have(
			"every entry of Q₁ lies in R",
			"∀i j:num. Q₁(i, j) ∈ R.carrier",
			By(q1Over, matrix.MatrixOverEntries.Read(R).At(n, Q1)))
		rowsIn2 := a.Have(
			"the entries of Q₁ with row r + 1 scaled by t − s lie in R",
			"∀i j:num. i < n ∧ j < n ⇒ COND(i = r + 1, (t - s) * Q₁(i, j), Q₁(i, j)) ∈ R.carrier",
			By(q1Entries, differenceIn, comm_ring.MulIn.Read(R)))
		q2Over := a.Have(
			"Q₂ is s matrix over R",
			"matrix_over(R, n, Q₂)",
			By(
				q2Def,
				rowsIn2,
				MatrixOverTruncation.Read(R).At(
					n, a.TermAs[Fun2[Nat, Nat, A]]("λi j:num. COND(i = r + 1, (t - s) * Q₁(i, j), Q₁(i, j))"))))
		second := a.Have(
			"scaling row r + 1 by t − s scales the determinant",
			"determinant(R, n, Q₂) = (t - s) * determinant(R, n, Q₁)",
			By(
				below,
				q1Over,
				q2Over,
				q2Def,
				DeterminantRowScale.Read(R).At(
					n, next, Q1, Q2, a.MemberOf[on.R](a.TermAs[A]("t - s"), differenceIn))))

		// Step three: add row r to row r + 1, which gives P.
		combined := a.Have(
			"P is Q₂ with row r added to row r + 1",
			"∀i j:num. i < n ∧ j < n ⇒ P(i, j) = COND(i = r + 1, Q₂(i, j) + R.one * Q₂(r, j), Q₂(i, j))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				b.Cases(b.Term("i = r + 1"))
				b.When(
					"at row r + 1, P's entry is Q's row r plus t times its row r + 1",
					func(c *Argument, at Fact) {
						lower := c.Have(
							"Q₂'s row r + 1 is t − s times Q's",
							"Q₂(i, j) = (t - s) * Q(r + 1, j)",
							ByArith(at, inside, q1Def, q2Def))
						upper := c.Have(
							"Q₂'s row r is Q's row r plus s times its row r + 1",
							"Q₂(r, j) = Q(r, j) + s * Q(r + 1, j)",
							ByArith(below, inside, q1Def, q2Def))
						c.Show(
							"the entries agree",
							CalcEq(
								Leg(
									c.TermAs[A]("Q(r, j) + t * Q(r + 1, j)"),
									"P's row r + 1 is Q's row r plus t times its row r + 1",
									ByArith(at, inside, rows.At(i, j))),
								Leg(
									c.TermAs[A]("(t - s) * Q(r + 1, j) + R.one * (Q(r, j) + s * Q(r + 1, j))"),
									"regroup in R",
									ByArith(R, sIn, tIn, entries.At(r, j), entries.At(next, j))),
								FinalLeg(
									"which is Q₂'s row r + 1 plus its row r",
									By(at, lower, upper))))
					})
				b.Otherwise(
					"off row r + 1, P's entry is Q₁'s, which is Q₂'s",
					func(c *Argument, off Fact) {
						c.Show(
							"the entries agree",
							By(off, inside, q1Def, q2Def, rows.At(i, j)))
					})
			}))
		third := a.Have(
			"adding row r to row r + 1 keeps the determinant",
			"determinant(R, n, P) = determinant(R, n, Q₂)",
			By(
				below,
				distinct,
				pOver,
				q2Over,
				combined,
				DeterminantRowAddition.Read(R).At(
					n, next, r, Q2, P, a.MemberOf[on.R](a.TermAs[A]("R.one"), comm_ring.OneIn.Read(R)))))
		a.Show(
			"the three steps multiply the determinant by t − s",
			By(first, second, third))
	}),
})}
