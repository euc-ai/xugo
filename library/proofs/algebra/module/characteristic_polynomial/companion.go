package characteristic_polynomial

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CompanionReciprocalPolynomial — the companion matrix of p lies over the ring, has reciprocal
// characteristic polynomial p and determinant (−1)^d·p(d): adding X times each row of its pencil
// to the next leaves a triangular matrix with ones on the diagonal and p in the last corner, and
// sliding its coefficient column to the front takes d − 1 adjacent swaps and leaves a triangular
// matrix whose diagonal is −p(d) followed by ones.
var CompanionReciprocalPolynomial = companionReciprocalPolynomialThm{family.Add(registry.ProofEntry{
	Name: "CompanionReciprocalPolynomial",
	Key:  "prop_fee7aef21b165fb7",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:num. ∀p:(num → A).",
		Hypotheses: []string{
			"∀i:num. p(i) ∈ R.carrier",
			"p(0) = R.one",
			"vec⟨suc(d)⟩(R.zero, p)",
		},
		Conclusion: "matrix_over(R, d, companion_matrix(R, d, p)) ∧ " +
			"matrix_reciprocal_polynomial(R, d, companion_matrix(R, d, p)) = p ∧ " +
			"determinant(R, d, companion_matrix(R, d, p)) = monoid_pow(R.mul, R.one, -R.one, d) * p(d)",
		Abbrev: Abbrev{
			{Name: "slide", Text: "λk:num. λr:num. λs:num. " +
				"    COND(r < d ∧ s < d, " +
				"        COND(s = k, R.neg(p(d - r)), COND(r = COND(s < k, suc(s), s), R.one, R.zero)), " +
				"        R.zero)"},
			{Name: "coords", Text: "{r:num | r < d}"},
			{Name: "pencil", Text: "matrix_reciprocal_pencil(R, d, companion_matrix(R, d, p))"},
			{Name: "reduced", Text: "λk:num. λr:num. λs:num. λm:num. " +
				"    COND(r < k ∧ r < d ∧ s < d, " +
				"        COND(m = 0, " +
				"            matrix_identity(R, d, r, s), " +
				"            COND(s + 1 = d ∧ m ≤ suc(r), p(d - r + (m - 1)), R.zero)), " +
				"        «pencil»(r, s, m))"},
		},
	}, companionReciprocalPolynomial),
	Reading: "The third hypothesis says p has degree at most d: p(i) is zero above d. At " +
		"d = 0 it forces p to be the constant one, the matrix is empty, and both determinants " +
		"are one. The equation of polynomials is an equation of coefficient sequences.",
})}

// shiftedColumnOver — with the coefficient column at any position the matrix lies over the
// ring: its entries are zero, one or a negated coefficient of p, and it vanishes outside the
// d by d block.
func shiftedColumnOver(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀d:num. ∀p:(num → A). ∀k:num.",
		Hypotheses: []string{"∀i:num. p(i) ∈ R.carrier"},
		Conclusion: "matrix_over(R, d, «slide»(k))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		p *Arrow[Nat, A],
		k *Expr[Nat],
		h Fact,
	) {
		a.Do(Simp(Fwd(matrix.MatrixOverEntries.Read(R))))
		a.Show(
			"check the entry carrier and the padding",
			SplitConj(Case(
				"each entry is a coefficient or a ring unit or zero",
				By(comm_ring.ZeroIn.Read(R), comm_ring.OneIn.Read(R), comm_ring.NegIn.Read(R), h)), Case(
				"the entries outside the square vanish",
				By(nat_order.NotLessThan))))
	})
}

// companionShiftedColumnDeterminant — Moving the coefficient column across the shifted basis columns changes the determinant sign at each step.
func companionShiftedColumnDeterminant(ctx *Script, over *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀d:num. ∀p:(num → A).",
		Hypotheses: []string{"∀i:num. p(i) ∈ R.carrier"},
		Conclusion: "∀k:num. " +
			"    k < d ⇒ determinant(R, d, «slide»(k)) = monoid_pow(R.mul, R.one, -R.one, suc(k)) * p(d)",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], d *Expr[Nat], p *Arrow[Nat, A], h Fact) {
		ring := a.TermAs[RingOps[A]]("R")
		signIn := a.Have(
			"every power of minus one belongs to the ring",
			"∀k:num.(monoid_pow(R.mul, R.one, R.neg(R.one), k) ∈ R.carrier)",
			By(
				comm_ring.OneIn.Read(R),
				comm_ring.NegIn.Read(R),
				comm_ring.MulMonoidOn.Read(R),
				comm_monoid.PowIn))
		a.Induct("k")
		a.Base(
			"the first position",
			func(a *Argument) {
				positive := a.Assume()
				startOver := a.Have(
					"the matrix at position zero lies over the ring",
					"matrix_over(R, d, «slide»(0))",
					By(R, h, At(over, ring, d, p, a.TermAs[Nat]("0"))))
				transposedOver := a.Have(
					"the transpose at position zero lies over the ring",
					"matrix_over(R, d, transpose(«slide»(0)))",
					Simp(Fwd(matrix.MatrixOverEntries.Read(R)), Fwd(matrix.TransposeDef)),
					By(startOver, At(matrix.MatrixOverEntries.Read(R), d, a.TermAs[Fun2[Nat, Nat, A]]("«slide»(0)"))))
				triangular := a.Have(
					"with the coefficient column first the transpose is upper triangular",
					"∀i j:num. j < i ∧ i < d ⇒ transpose(«slide»(0), i, j) = R.zero",
					Simp(Fwd(matrix.TransposeDef)),
					ByArith(positive))
				diagonalProduct := a.Have(
					"its determinant is the product of its diagonal entries",
					"determinant(R, d, transpose(«slide»(0))) = "+
						"module_sum(R.mul, R.one, «coords», λk:num. transpose(«slide»(0), k, k))",
					By(
						triangular,
						transposedOver,
						At(
							determinant.DeterminantTriangular.Read(R),
							d,
							a.TermAs[Fun2[Nat, Nat, A]]("transpose(«slide»(0))"))))
				multiplication := a.Have(
					"the ring multiplication is a commutative monoid",
					"comm_monoid_on(R.carrier, R.mul, R.one)",
					By(comm_ring.MulMonoidOn.Read(R)))
				otherEntries := a.Have(
					"all diagonal entries away from zero are one",
					"∀k:num. k ∈ delete(«coords», 0) ⇒ transpose(«slide»(0), k, k) = R.one",
					Simp(Fwd(matrix.TransposeDef)),
					ByArith(set_basic.InDelete))
				otherProduct := a.Have(
					"their product is one",
					"module_sum(R.mul, R.one, delete(«coords», 0), λk:num. transpose(«slide»(0), k, k)) = R.one",
					By(
						otherEntries,
						At(num_segment.FiniteBelowStrict, d),
						At(finite_set.FiniteDeleteImp.Inst[Nat](), a.TermAs[Set[Nat]]("«coords»"), a.TermAs[Nat]("0")),
						At(
							finite_sum.ModuleSumIdentity.Read(multiplication),
							a.TermAs[Set[Nat]]("delete(«coords», 0)"),
							a.TermAs[Fun[Nat, A]]("λk:num. transpose(«slide»(0), k, k)"))))
				firstEntry := a.Have(
					"the first diagonal entry is minus the leading coefficient",
					"transpose(«slide»(0), 0, 0) = R.neg(p(d))",
					Simp(Fwd(matrix.TransposeDef)),
					ByArith(positive))
				splitDiagonal := a.Have(
					"separate the first entry from the product of ones",
					"module_sum(R.mul, R.one, «coords», λk:num.transpose(«slide»(0), k, k)) = "+
						"R.mul(transpose(«slide»(0), 0, 0), R.one)",
					By(
						positive,
						otherProduct,
						transposedOver,
						At(matrix.MatrixOverEntries.Read(R), d, a.TermAs[Fun2[Nat, Nat, A]]("transpose(«slide»(0))")),
						At(
							finite_sum.ModuleSumDelete.Read(multiplication),
							a.TermAs[Set[Nat]]("«coords»"),
							a.TermAs[Nat]("0"),
							a.TermAs[Fun[Nat, A]]("λk:num. transpose(«slide»(0), k, k)")),
						At(num_segment.FiniteBelowStrict, d)))
				a.Show(
					"the first diagonal entry gives the initial signed coefficient",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					ByArith(
						At(h, d),
						firstEntry,
						diagonalProduct,
						splitDiagonal,
						startOver,
						At(determinant.DeterminantTranspose.Read(R), d, a.TermAs[Fun2[Nat, Nat, A]]("«slide»(0)"))))
			})
		a.Step(
			"advance by one position",
			func(a *Argument, ih Fact) {
				active := a.Assume()
				adjacent := a.Have(
					"both positions are active and distinct",
					"k < d ∧ k ≠ suc(k)",
					ByArith(active))
				swap := a.Have(
					"moving the coefficient column one place right swaps two adjacent columns",
					"(«slide»(suc(k))) = λr:num. λs:num. «slide»(k, r, permutation_map(transposition(k, suc(k)), s))",
					Derive(func(a *Argument) {
						a.Do(Funext())
						a.Do(Simp(Fwd(symmetric_group.MapTransposition)))
						a.FixAs[Nat]("r")
						a.FixAs[Nat]("s")
						a.Cases(a.Term("s = k"))
						a.When(
							"the old coefficient position receives its neighboring column",
							func(a *Argument, moved Fact) {
								a.Show(
									"the shifted basis vector occupies the old position",
									ByArith(moved, active))
							})
						a.Otherwise(
							"consider the other positions",
							func(a *Argument, unchanged Fact) {
								a.Cases(a.Term("s = suc(k)"))
								a.When(
									"the new position receives the coefficient column",
									func(a *Argument, neighbor Fact) {
										a.Show(
											"the coefficient column moves to its successor",
											ByArith(unchanged, neighbor, active))
									})
								a.Otherwise(
									"all other columns keep their entries",
									func(a *Argument, other Fact) {
										a.Show(
											"the swap fixes this column",
											ByArith(unchanged, other, active))
									})
							})
					}))
				flip := a.Have(
					"this swap negates the determinant",
					"determinant(R, d, «slide»(suc(k))) = R.neg(determinant(R, d, «slide»(k)))",
					By(
						swap,
						R,
						h,
						At(over, ring, d, p, a.TermAs[Nat]("k")),
						adjacent,
						active,
						At(determinant.DeterminantAlternating.Read(R), d)))
				nextSign := a.Have(
					"the next power of minus one contributes one more factor",
					"monoid_pow(R.mul, R.one, R.neg(R.one), suc(suc(k))) = "+
						"R.mul(R.neg(R.one), monoid_pow(R.mul, R.one, R.neg(R.one), suc(k)))",
					By(comm_monoid.MonoidPowDef))
				signedProduct := a.Have(
					"the extra sign negates the signed leading coefficient",
					"R.mul(monoid_pow(R.mul, R.one, R.neg(R.one), suc(suc(k))), p(d)) = "+
						"R.neg(R.mul(monoid_pow(R.mul, R.one, R.neg(R.one), suc(k)), p(d)))",
					Simp(Fwd(nextSign)),
					ByArith(R, At(h, d), At(signIn, a.TermAs[Nat]("suc(k)"))))
				a.Show(
					"the adjacent swap gives the next signed coefficient",
					By(ih, adjacent, flip, signedProduct))
			})
	})
}

// determinantRowAddition — adding t times row j to a different row i leaves the determinant
// unchanged: in the transpose the sum splits by column multilinearity, and the added part is a
// multiple of a matrix with two equal columns.
func determinantRowAddition(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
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
					determinant.DeterminantEqualColumns.Read(R),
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
			a.Unfolded(
				determinant.DeterminantColumnMultilinear.Read(R).At(n), determinant.ColumnMultilinearDef),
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
				At(determinant.DeterminantInCarrier.Read(R), n, transposed)))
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
				At(determinant.DeterminantTranspose.Read(R), n, V),
				At(determinant.DeterminantTranspose.Read(R), n, U)))
	})
}

// polynomialAddCoefficients — polynomials add coefficient by coefficient.
func polynomialAddCoefficients(ctx *Script) *GoalStackNode {
	return ctx.Lemma(
		"∀R:ring_ops(A). ∀u v:(num → A). ∀l:num. polynomial_ring(R).add(u, v, l) = R.add(u(l), v(l))",
		func(a *Argument, R *Expr[RingOps[A]], u, v *Arrow[Nat, A], l *Expr[Nat]) {
			a.Show(
				"the polynomial ring adds sequences entrywise",
				Simp(Fwd(polynomial.PolynomialRingDef), Fwd(vec_space.VecAddDef)),
				Refl())
		})
}

// reducedCoefficients — every coefficient of every stage of the elimination lies in the ring:
// it is zero, one, or a coefficient of p, up to sign.
func reducedCoefficients(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀d:num. ∀p:(num → A). ∀k r s m:num.",
		Hypotheses: []string{"∀i:num. p(i) ∈ R.carrier"},
		Conclusion: "«reduced»(k, r, s, m) ∈ R.carrier",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		p *Arrow[Nat, A],
		k, r, s, m *Expr[Nat],
		h Fact,
	) {
		a.Show(
			"each coefficient is zero, one or a coefficient of p, up to sign",
			Simp(Fwd(matrixReciprocalPencilDef), Fwd(CompanionMatrixDef), Fwd(matrix.MatrixIdentityDef)),
			By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R), comm_ring.NegIn.Read(R), h))
	})
}

// companionEliminationStep — one elimination step: adding X times row k − 1 of «reduced»(k) to
// its row k gives «reduced»(k + 1), whose other rows are those of «reduced»(k). In degree n the
// new row k has its old coefficient plus the coefficient of row k − 1 in degree n − 1: the −X
// below the diagonal cancels against X times the one above it, and the last column gains
// p(d − k + 1)·X² + … + p(d)·X^(k+1).
func companionEliminationStep(ctx *Script, addAt, coefficients *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:num. ∀p:(num → A). ∀k r s:num.",
		Hypotheses: []string{
			"∀i:num. p(i) ∈ R.carrier",
			"0 < k ∧ k < d",
			"r < d ∧ s < d",
		},
		Conclusion: "«reduced»(suc(k), r, s) = " +
			"COND(r = k, " +
			"    polynomial_ring(R).add(«reduced»(k, r, s), " +
			"        polynomial_ring(R).mul(basis_vector(R.zero, R.one, 1), «reduced»(k, k - 1, s))), " +
			"    «reduced»(k, r, s))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		p *Arrow[Nat, A],
		k, r, s *Expr[Nat],
		h, active, inside Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		a.Cases(a.Term("r = k"))
		a.When(
			"reduce the current row",
			func(a *Argument, current Fact) {
				previousRow := a.TermAs[Fun[Nat, A]]("«reduced»(k, k - 1, s)")
				shift := a.Have(
					"multiplication by X shifts the previous row up one degree",
					"∀m:num. "+
						"    polynomial_ring(R).mul(basis_vector(R.zero, R.one, 1), «reduced»(k, k - 1, s), m) = "+
						"    COND(1 ≤ m, «reduced»(k, k - 1, s, m - 1), R.zero)",
					Simp(Fwd(polynomial.PolynomialRingDef)),
					By(
						R,
						h,
						At(coefficients, ring, d, p, k, a.TermAs[Nat]("k - 1"), s),
						At(
							polynomial.PolynomialMulComm.Read(R),
							a.TermAs[Fun[Nat, A]]("basis_vector(R.zero, R.one, 1)"),
							previousRow),
						At(polynomial.PolynomialMulBasisVector.Read(R), previousRow, a.TermAs[Nat]("1")),
						polynomial.BasisVectorOver.Read(R).At(a.TermAs[Nat]("1")),
						polynomial.CoefficientIn))
				newRow := a.Have(
					"the changed row is its old value plus X times the previous row",
					"«reduced»(suc(k), k, s) = "+
						"polynomial_ring(R).add(«reduced»(k, k, s), "+
						"    polynomial_ring(R).mul(basis_vector(R.zero, R.one, 1), «reduced»(k, k - 1, s)))",
					Derive(func(a *Argument) {
						a.Do(Funext())
						a.FixAs[Nat]("n")
						a.Do(Simp(Fwd(addAt), Fwd(shift)))
						assigned := a.Have(
							"the new stage has reached row k",
							"k < suc(k) ∧ k < d ∧ s < d",
							ByArith(active, inside))
						notAssigned := a.Have(
							"the old stage has not reached row k",
							"¬(k < k ∧ k < d ∧ s < d)",
							ByArith(active))
						previous := a.Have(
							"the old stage has reached the preceding row",
							"k - 1 < k ∧ k - 1 < d ∧ s < d",
							ByArith(active, inside))
						nextValue := a.Have(
							"read the new row at degree n",
							"«reduced»(suc(k), k, s, n) = "+
								"COND(n = 0, COND(k = s, R.one, R.zero), COND(s + 1 = d ∧ n ≤ suc(k), p(d - k + (n - 1)), R.zero))",
							Simp(Fwd(matrix.MatrixIdentityDef)),
							By(assigned))
						oldValue := a.Have(
							"the old row still has the constant and linear terms of the pencil",
							"«reduced»(k, k, s, n) = "+
								"COND(n = 0, "+
								"    COND(k = s, R.one, R.zero), "+
								"    COND(n = 1, -COND(s + 1 = d, -p(d-k), COND(k = s+1, R.one, R.zero)), R.zero))",
							Simp(Fwd(matrixReciprocalPencilDef), Fwd(CompanionMatrixDef), Fwd(matrix.MatrixIdentityDef)),
							By(notAssigned, active, inside))
						previousValue := a.Have(
							"read the preceding row one degree lower",
							"«reduced»(k, k - 1, s, n - 1) = "+
								"COND(n - 1 = 0, "+
								"    COND(k - 1 = s, R.one, R.zero), "+
								"    COND(s + 1 = d ∧ n - 1 ≤ suc(k - 1), p(d - (k - 1) + (n - 1 - 1)), R.zero))",
							Simp(Fwd(matrix.MatrixIdentityDef)),
							By(previous))
						a.Do(Simp(Fwd(nextValue), Fwd(oldValue), Fwd(previousValue)))
						a.Cases(a.Term("n = 0"))
						a.When(
							"degree zero comes from the original row",
							func(a *Argument, constant Fact) {
								unshifted := a.Have(
									"degree zero receives no shifted contribution",
									"¬(1 ≤ n)",
									ByArith(constant))
								neutral := a.Have(
									"adding zero preserves both possible constant entries",
									"R.one + R.zero = R.one ∧ R.zero + R.zero = R.zero",
									ByArith(R))
								a.Show(
									"the constant coefficient is unchanged",
									By(neutral, unshifted, constant))
							})
						a.Otherwise(
							"positive degrees can receive a shifted term",
							func(a *Argument, positive Fact) {
								a.Cases(a.Term("n = 1"))
								a.When(
									"degree one receives the previous constant term",
									func(a *Argument, linear Fact) {
										linearIndices := a.Have(
											"at degree one the preceding row contributes its constant coefficient",
											"1 ≤ n ∧ "+
												"n - 1 = 0 ∧ "+
												"n ≤ suc(k) ∧ "+
												"(k - 1 = s ⇔ k = s + 1) ∧ "+
												"(s + 1 = d ⇒ k - 1 ≠ s) ∧ "+
												"d - k + (n - 1) = d - k",
											ByArith(linear, active))
										coefficientIn := a.Have(
											"the coefficient belongs to the ring",
											"p(d - k) ∈ R.carrier",
											By(h))
										cancellation := a.Have(
											"the two subdiagonal terms cancel and the last column recovers its coefficient",
											"((R.add(R.neg(R.neg(p(d - k))), R.zero) = p(d - k)) ∧ (R.add(R.neg(R.one), R.one) = R.zero)) ∧ "+
												"(R.add(R.neg(R.zero), R.zero) = R.zero)",
											ByArith(R, coefficientIn))
										a.Show(
											"the degree-one terms give the indicated coefficient",
											By(linear, positive, linearIndices, cancellation))
									})
								a.Otherwise(
									"higher degrees receive only shifted coefficients",
									func(a *Argument, higher Fact) {
										higherIndices := a.Have(
											"shifting a higher coefficient also shifts its row bound by one",
											"1 ≤ n ∧ "+
												"n - 1 ≠ 0 ∧ "+
												"(n - 1 ≤ suc(k - 1) ⇔ n ≤ suc(k)) ∧ "+
												"d - k + (n - 1) = d - (k - 1) + (n - 1 - 1)",
											ByArith(higher, positive, active))
										coefficientIn := a.Have(
											"the shifted coefficient belongs to the ring",
											"p(d - k + (n - 1)) ∈ R.carrier",
											By(h))
										leftZero := a.Have(
											"the new coefficient is zero plus the shifted coefficient",
											"(R.add(R.zero, R.zero) = R.zero) ∧ (R.add(R.zero, p((d - k) + (n - 1))) = p((d - k) + (n - 1)))",
											ByArith(R, coefficientIn))
										a.Show(
											"the two higher-degree coefficient formulas agree",
											By(higher, positive, higherIndices, leftZero))
									})
							})
					}))
				a.Show(
					"read the updated row at its index",
					By(current, newRow))
			})
		a.Otherwise(
			"the other rows remain unchanged",
			func(a *Argument, other Fact) {
				a.Do(Funext())
				sameRange := a.Have(
					"the row lies in the same range before and after this step",
					"r < suc(k) ⇔ r < k",
					ByArith(other))
				a.Show(
					"the unchanged range gives the same entry at both stages",
					By(sameRange, other))
			})
	})
}

// companionPencilDeterminant — the pencil I − X·C of the companion C has determinant p. The
// pencil «pencil» has ones on the diagonal, −X just below it, and the coefficients of p down
// the last column: p(d)·X in the top row, p(d − 1)·X under it, and 1 + p(1)·X in the corner.
// Adding X times row k − 1 to row k, for k = 1, …, d − 1 in turn, clears the −X below the
// diagonal. «reduced»(k) is the pencil with its rows r < k in reduced form: such a row is the
// identity's in degree 0 and holds p(d − r)·X + p(d − r + 1)·X² + … + p(d)·X^(r+1) in its last
// column; the rows from k on are the pencil's. Each step leaves the determinant unchanged, and
// «reduced»(d) is upper triangular, with ones on the diagonal above the corner and p in it.
func companionPencilDeterminant(
	ctx *Script,
	rowAdd, coefficients, step *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:num. ∀p:(num → A).",
		Hypotheses: []string{
			"∀i:num. p(i) ∈ R.carrier",
			"p(0) = R.one",
			"vec⟨suc(d)⟩(p)",
		},
		Conclusion: "determinant(polynomial_ring(R), d, «pencil») = p",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], d *Expr[Nat], p *Arrow[Nat, A], h Fact) {
		ring := a.TermAs[RingOps[A]]("R")
		polyRing := a.Have(
			"the coefficient polynomials form a commutative ring",
			"comm_ring_on(polynomial_ring(R))",
			By(polynomial.PolynomialRingOn.Read(R)))
		support := a.Have(
			"each intermediate entry vanishes from degree d plus two onward",
			"∀k r s:num. vec⟨suc(suc(d))⟩(R.zero, «reduced»(k, r, s))",
			Derive(func(a *Argument) {
				a.Do(Simp(Fwd(vec_space.VecDef), Fwd(matrixReciprocalPencilDef)))
				a.FixAs[Nat]("k")
				a.FixAs[Nat]("r")
				a.FixAs[Nat]("s")
				a.FixAs[Nat]("i")
				large := a.Assume()
				cutoff := a.Have(
					"the degree is beyond both the linear pencil and the shifted row",
					"i ≠ 0 ∧ i ≠ 1 ∧ (r < d ⇒ ¬(i ≤ suc(r)))",
					ByArith(large))
				a.Show(
					"the coefficient vanishes beyond the common bound",
					By(cutoff))
			}))
		entries := a.Have(
			"every intermediate entry is a polynomial",
			"∀k r s:num. («reduced»(k, r, s)) ∈ polynomial_ring(R).carrier",
			Derive(func(a *Argument) {
				a.Do(Simp(Fwd(polynomial.PolynomialRingDef), Fwd(polynomial.PolynomialOverDef)))
				a.FixAs[Nat]("k")
				a.FixAs[Nat]("r")
				a.FixAs[Nat]("s")
				finiteSupport := a.Have(
					"the common bound witnesses finite support",
					"∃N:num. vec⟨N⟩(R.zero, «reduced»(k, r, s))",
					Witness(a.TermAs[Nat]("suc(suc(d))")),
					By(At(support, a.TermAs[Nat]("k"), a.TermAs[Nat]("r"), a.TermAs[Nat]("s"))))
				a.Show(
					"bounded support and carrier coefficients give a polynomial",
					BySets(
						finiteSupport,
						R,
						h,
						At(coefficients, ring, d, p, a.TermAs[Nat]("k"), a.TermAs[Nat]("r"), a.TermAs[Nat]("s"))))
			}))
		padding := a.Have(
			"the intermediate matrices vanish outside the square",
			"∀k r s:num. d ≤ r ∨ d ≤ s ⇒ («reduced»(k, r, s)) = polynomial_ring(R).zero",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("k")
				a.FixAs[Nat]("r")
				a.FixAs[Nat]("s")
				outside := a.Assume()
				a.Do(Funext())
				a.Do(Simp(
					Fwd(polynomial.PolynomialRingDef),
					Fwd(vec_space.VecZeroDef),
					Fwd(matrixReciprocalPencilDef)))
				guards := a.Have(
					"both active-entry guards fail",
					"¬(r < k ∧ r < d ∧ s < d) ∧ ¬(r < d ∧ s < d)",
					ByArith(outside))
				a.Show(
					"the padded entry is the zero polynomial",
					By(guards))
			}))
		over := a.Have(
			"every intermediate matrix is over the polynomial ring",
			"∀k:num. matrix_over(polynomial_ring(R), d, «reduced»(k))",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("k")
				a.Show(
					"each stage satisfies the matrix entry conditions",
					By(
						At(entries, a.TermAs[Nat]("k")),
						At(padding, a.TermAs[Nat]("k")),
						At(
							matrix.MatrixOverEntries.Read(polyRing), d, a.TermAs[Fun3[Nat, Nat, Nat, A]]("«reduced»(k)"))))
			}))
		indeterminate := a.Have(
			"the indeterminate belongs to the polynomial ring",
			"basis_vector(R.zero, R.one, 1) ∈ polynomial_ring(R).carrier",
			Simp(Fwd(polynomial.PolynomialRingDef)),
			BySets(polynomial.BasisVectorOver.Read(R)))
		initial := a.Have(
			"before any rows are reduced the matrix is the original pencil",
			"(«reduced»(0)) = «pencil»",
			Derive(func(a *Argument) {
				a.Do(Funext())
				a.FixAs[Nat]("r")
				a.FixAs[Nat]("s")
				a.FixAs[Nat]("m")
				a.Show(
					"no row index lies below zero",
					By(nat_order.LessThanZeroClause))
			}))
		firstRow := a.Have(
			"the first row already has its reduced form",
			"(«reduced»(1)) = «pencil»",
			Derive(func(a *Argument) {
				a.Do(Funext())
				a.FixAs[Nat]("r")
				a.FixAs[Nat]("s")
				a.FixAs[Nat]("m")
				a.Cases(a.Term("r < 1 ∧ r < d ∧ s < d"))
				a.When(
					"the first active row already has the required coefficients",
					func(a *Argument, active Fact) {
						initialIndices := a.Have(
							"the only row before one is zero and its positive degree can only be one",
							"r = 0 ∧ "+
								"(r < d ∧ s < d) ∧ "+
								"(m ≠ 0 ⇒ (m ≤ suc(r) ⇔ m = 1)) ∧ "+
								"r ≠ s + 1 ∧ "+
								"(m = 1 ⇒ d - r + (m - 1) = d - r)",
							ByArith(active))
						doubleNegation := a.Have(
							"the two signs of the leading pencil coefficient cancel",
							"(R.neg(R.neg(p(d - r))) = p(d - r)) ∧ (R.neg(R.zero) = R.zero)",
							Derive(func(a *Argument) {
								coefficientIn := a.Have(
									"the first-row coefficient belongs to the ring",
									"p(d - r) ∈ R.carrier",
									By(h))
								a.Show(
									"remove the two coefficient signs",
									ByArith(R, coefficientIn))
							}))
						a.Show(
							"the linear pencil agrees with the reduced first row",
							Simp(Fwd(matrixReciprocalPencilDef), Fwd(CompanionMatrixDef)),
							By(initialIndices, doubleNegation, active))
					})
				a.Otherwise(
					"all other entries still read the pencil",
					func(a *Argument, other Fact) {
						a.Show(
							"the guard leaves this entry untouched",
							By(other))
					})
			}))
		invariant := a.Have(
			"row elimination preserves the determinant at every stage",
			Statement{
				Binders: "∀k:num.",
				Hypotheses: []string{
					"k ≤ d",
				},
				Conclusion: "determinant(polynomial_ring(R), d, «reduced»(k)) = " +
					"determinant(polynomial_ring(R), d, «pencil»)",
			},
			Derive(func(a *Argument) {
				a.Induct("k")
				a.Base(
					"before any elimination",
					func(a *Argument) {
						a.Show(
							"the initial matrix is the pencil",
							By(initial))
					})
				a.Step(
					"one more elimination stage",
					func(a *Argument, ih Fact) {
						bounded := a.Assume()
						a.Cases(a.Term("k = 0"))
						a.When(
							"the initial row needs no row operation",
							func(a *Argument, zero Fact) {
								successor := a.Have(
									"the first step has index one",
									"suc(k) = 1",
									ByArith(zero))
								a.Show(
									"the first stage has the same entries as the pencil",
									Simp(Fwd(successor), Fwd(firstRow)),
									TrivialNormalized())
							})
						a.Otherwise(
							"add X times the preceding row",
							func(a *Argument, positive Fact) {
								rowBounds := a.Have(
									"the current row and its predecessor are active and distinct",
									"0 < k ∧ k < d ∧ k - 1 < d ∧ k ≠ k - 1 ∧ k ≤ d",
									ByArith(positive, bounded))
								rowStep := a.Have(
									"the elementary row addition leaves this determinant unchanged",
									"determinant(polynomial_ring(R), d, «reduced»(suc(k))) = "+
										"determinant(polynomial_ring(R), d, «reduced»(k))",
									By(
										polyRing,
										rowBounds,
										indeterminate,
										At(over, a.TermAs[Nat]("k")),
										At(over, a.TermAs[Nat]("suc(k)")),
										R,
										h,
										At(step, ring, d, p, a.TermAs[Nat]("k")),
										At(
											rowAdd,
											a.TermAs[RingOps[Fun[Nat, A]]]("polynomial_ring(R)"),
											d,
											a.TermAs[Nat]("k"),
											a.TermAs[Nat]("k - 1"),
											a.TermAs[Fun3[Nat, Nat, Nat, A]]("«reduced»(k)"),
											a.TermAs[Fun3[Nat, Nat, Nat, A]]("«reduced»(suc(k))"),
											a.TermAs[Fun[Nat, A]]("basis_vector(R.zero, R.one, 1)"))))
								a.Show(
									"combine the row operation with the induction hypothesis",
									By(ih, rowBounds, rowStep))
							})
					})
			}))
		upper := a.Have(
			"the fully reduced pencil is upper triangular",
			"∀i j:num. j < i ∧ i < d ⇒ («reduced»(d, i, j)) = polynomial_ring(R).zero",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("i")
				a.FixAs[Nat]("j")
				below := a.Assume()
				a.Do(Funext())
				a.Do(Simp(
					Fwd(polynomial.PolynomialRingDef),
					Fwd(vec_space.VecZeroDef),
					Fwd(matrix.MatrixIdentityDef)))
				guards := a.Have(
					"a position below the diagonal is off the diagonal and before the final column",
					"i < d ∧ i < d ∧ j < d ∧ i ≠ j ∧ j + 1 ≠ d",
					ByArith(below))
				a.Show(
					"below the diagonal the entry is zero in every degree",
					By(guards))
			}))
		product := a.Have(
			"its determinant is the product of the diagonal entries",
			"determinant(polynomial_ring(R), d, «reduced»(d)) = "+
				"module_sum(polynomial_ring(R).mul, polynomial_ring(R).one, «coords», λk:num. «reduced»(d, k, k))",
			By(
				upper,
				At(over, d),
				At(
					determinant.DeterminantTriangular.Read(polyRing),
					d,
					a.TermAs[Fun3[Nat, Nat, Nat, A]]("«reduced»(d)"))))
		units := a.Have(
			"each diagonal entry before the last is one",
			"∀k:num. k < d ∧ k + 1 ≠ d ⇒ («reduced»(d, k, k)) = polynomial_ring(R).one",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("k")
				early := a.Assume()
				a.Show(
					"only the constant coefficient is one",
					Funext(),
					Simp(
						Fwd(polynomial.PolynomialRingDef),
						Fwd(vec_space.BasisVectorDef),
						Fwd(matrix.MatrixIdentityDef)),
					By(early))
			}))
		lastEntry := a.Have(
			"the last diagonal entry has exactly the coefficients of p",
			"∀k:num. k + 1 = d ⇒ («reduced»(d, k, k)) = p",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("k")
				last := a.Assume()
				a.Do(Funext())
				a.FixAs[Nat]("m")
				a.Do(Simp(Fwd(matrix.MatrixIdentityDef)))
				lastIndices := a.Have(
					"at the last row the coefficient index simplifies to its degree",
					"k < d ∧ suc(k) = d ∧ (m ≠ 0 ⇒ d - k + (m - 1) = m)",
					ByArith(last))
				tail := a.Have(
					"the prescribed polynomial vanishes above degree d",
					"d < m ⇒ p(m) = R.zero",
					ByArith(h, vec_space.VecDef))
				pastLast := a.Have(
					"a coefficient beyond the last row lies above degree d",
					"¬(m ≤ suc(k)) ⇒ d < m",
					ByArith(lastIndices))
				a.Show(
					"read p at every degree of the last diagonal entry",
					By(last, h, tail, pastLast, lastIndices))
			}))
		polynomialIn := a.Have(
			"the coefficient sequence p belongs to the polynomial ring",
			"p ∈ polynomial_ring(R).carrier",
			Derive(func(a *Argument) {
				a.Do(Simp(Fwd(polynomial.PolynomialRingDef), Fwd(polynomial.PolynomialOverDef)))
				bounded := a.Have(
					"the given degree bound witnesses finite support",
					"∃N:num. vec⟨N⟩(R.zero, p)",
					Witness(a.TermAs[Nat]("suc(d)")),
					By(h))
				a.Show(
					"the given support and coefficient bounds define a polynomial",
					BySets(bounded, h))
			}))
		multiplication := a.Have(
			"the polynomial multiplication is a commutative monoid",
			"comm_monoid_on(polynomial_ring(R).carrier, polynomial_ring(R).mul, polynomial_ring(R).one)",
			By(comm_ring.MulMonoidOn.Read(polyRing)))
		sameDet := a.Have(
			"the pencil and the final triangular matrix have the same determinant",
			"determinant(polynomial_ring(R), d, «pencil») = determinant(polynomial_ring(R), d, «reduced»(d))",
			ByArith(At(invariant, d)))
		a.Cases(a.Term("d = 0"))
		a.When(
			"the zero-dimensional pencil has determinant one",
			func(a *Argument, emptySize Fact) {
				constant := a.Have(
					"at size zero the polynomial is the constant one",
					"p = polynomial_ring(R).one",
					Derive(func(a *Argument) {
						a.Do(Funext())
						a.Do(Simp(Fwd(polynomial.PolynomialRingDef), Fwd(vec_space.BasisVectorDef)))
						a.FixAs[Nat]("m")
						a.Cases(a.Term("m = 0"))
						a.When(
							"the constant coefficient is one",
							func(a *Argument, constant Fact) {
								a.Show(
									"use the prescribed constant coefficient",
									By(Normalized, h, constant))
							})
						a.Otherwise(
							"the remaining coefficients vanish",
							func(a *Argument, positive Fact) {
								above := a.Have(
									"every positive degree is outside the size-zero bound",
									"suc(d) ≤ m",
									ByArith(emptySize, positive))
								a.Show(
									"the degree bound forces this positive coefficient to vanish",
									By(
										h,
										above,
										positive,
										At(vec_space.VecDef.Inst[A](), a.TermAs[A]("R.zero"), a.TermAs[Nat]("suc(d)"), p)))
							})
					}))
				emptyDiagonal := a.Have(
					"the empty diagonal consists entirely of units",
					"∀k:num. k ∈ «coords» ⇒ («reduced»(d, k, k)) = polynomial_ring(R).one",
					By(emptySize, nat_order.LessThanZeroClause))
				a.Show(
					"the empty product equals p",
					By(
						constant,
						sameDet,
						product,
						emptyDiagonal,
						At(
							finite_sum.ModuleSumIdentity.Read(multiplication),
							a.TermAs[Set[Nat]]("«coords»"),
							a.TermAs[Fun2[Nat, Nat, A]]("λk:num. «reduced»(d, k, k)")),
						At(num_segment.FiniteBelowStrict, d)))
			})
		a.Otherwise(
			"split off the last diagonal entry",
			func(a *Argument, positiveSize Fact) {
				lastPosition := a.Have(
					"the predecessor of d is the last active index",
					"d - 1 < d ∧ d - 1 + 1 = d",
					ByArith(positiveSize))
				otherUnits := a.Have(
					"the remaining diagonal entries are all one",
					"∀k:num. k ∈ delete(«coords», d - 1) ⇒ («reduced»(d, k, k)) = polynomial_ring(R).one",
					Derive(func(a *Argument) {
						a.FixAs[Nat]("k")
						other := a.Assume()
						early := a.Have(
							"the remaining index is active and is before the final column",
							"k < d ∧ k + 1 ≠ d",
							ByArith(other, set_basic.InDelete))
						a.Show(
							"apply the unit diagonal formula before the last index",
							By(early, At(units, a.TermAs[Nat]("k"))))
					}))
				otherProduct := a.Have(
					"the product of the remaining entries is one",
					"module_sum(polynomial_ring(R).mul, "+
						"    polynomial_ring(R).one, "+
						"    delete(«coords», d - 1), "+
						"    λk:num. «reduced»(d, k, k)) = "+
						"polynomial_ring(R).one",
					By(
						otherUnits,
						At(num_segment.FiniteBelowStrict, d),
						At(finite_set.FiniteDeleteImp.Inst[Nat](), a.TermAs[Set[Nat]]("«coords»"), a.TermAs[Nat]("d - 1")),
						At(
							finite_sum.ModuleSumIdentity.Read(multiplication),
							a.TermAs[Set[Nat]]("delete(«coords», d - 1)"),
							a.TermAs[Fun2[Nat, Nat, A]]("λk:num. «reduced»(d, k, k)"))))
				fullProduct := a.Have(
					"separating the last entry gives p times one",
					"module_sum(polynomial_ring(R).mul, "+
						"    polynomial_ring(R).one, "+
						"    «coords», "+
						"    λk:num. «reduced»(d, k, k)) = "+
						"polynomial_ring(R).mul(p, polynomial_ring(R).one)",
					By(
						lastPosition,
						At(lastEntry, a.TermAs[Nat]("d - 1")),
						otherProduct,
						At(entries, d),
						At(num_segment.FiniteBelowStrict, d),
						At(
							finite_sum.ModuleSumDelete.Read(multiplication),
							a.TermAs[Set[Nat]]("«coords»"),
							a.TermAs[Nat]("d - 1"),
							a.TermAs[Fun2[Nat, Nat, A]]("λk:num. «reduced»(d, k, k)"))))
				a.Show(
					"multiply p by the product of units",
					By(
						product,
						polynomialIn,
						sameDet,
						fullProduct,
						At(comm_monoid.RightIdentityOn.Read(multiplication), p)))
			})
	})
}

// companionReciprocalPolynomial — Combine the elimination of the polynomial pencil with the sign of moving the coefficient column.
func companionReciprocalPolynomial(ctx *Script, headline string) *GoalStackNode {
	over := shiftedColumnOver(ctx)
	slideDet := companionShiftedColumnDeterminant(ctx, over)
	rowAdd := determinantRowAddition(ctx)
	addAt := polynomialAddCoefficients(ctx)
	coefficients := reducedCoefficients(ctx)
	step := companionEliminationStep(ctx, addAt, coefficients)
	pencil := companionPencilDeterminant(ctx, rowAdd, coefficients, step)
	return ctx.Theorem(headline, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		p *Arrow[Nat, A],
		given Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		atLast := a.Have(
			"the companion matrix is the coefficient column slid to the last position",
			"companion_matrix(R, d, p) = «slide»(d - 1)",
			Derive(func(a *Argument) {
				a.Do(Funext())
				a.Do(Simp(Fwd(CompanionMatrixDef)))
				a.FixAs[Nat]("r")
				a.FixAs[Nat]("s")
				a.Cases(a.Term("r < d ∧ s < d"))
				a.When(
					"an entry of the d by d block",
					func(a *Argument, inside Fact) {
						a.Cases(a.Term("s = d - 1"))
						a.When(
							"the last column contains the coefficients",
							func(a *Argument, last Fact) {
								a.Show(
									"the final column reads the signed coefficient",
									ByArith(last, inside))
							})
						a.Otherwise(
							"the remaining columns are shifted basis vectors",
							func(a *Argument, other Fact) {
								a.Show(
									"the subdiagonal is shifted by one row",
									ByArith(other, inside))
							})
					})
				a.Otherwise(
					"both matrices vanish outside the block",
					func(a *Argument, outside Fact) {
						a.Show(
							"the entry is zero on both sides",
							By(Normalized, outside))
					})
			}))
		a.Show(
			"evaluate the companion and its polynomial pencil",
			SplitConjAll(
				Case(
					"the companion lies over the ring",
					By(R, given, atLast, At(over, ring, d, p, a.TermAs[Nat]("d - 1")))),
				Case(
					"its pencil has determinant p",
					Simp(Fwd(MatrixReciprocalPolynomialDef)),
					By(R, given, At(pencil, ring, d, p))),
				Case(
					"the determinant of the companion",
					Derive(func(a *Argument) {
						a.Cases(a.Term("d = 0"))
						a.When(
							"the empty companion has determinant one",
							func(a *Argument, emptySize Fact) {
								empty := a.Have(
									"at size zero the companion matrix is the empty identity",
									"companion_matrix(R, d, p) = matrix_identity(R, d)",
									Funext(),
									Simp(Fwd(CompanionMatrixDef), Fwd(matrix.MatrixIdentityDef)),
									ByArith(emptySize))
								emptySign := a.Have(
									"the zeroth power of minus one is one",
									"monoid_pow(R.mul, R.one, R.neg(R.one), d) = R.one",
									By(emptySize, comm_monoid.MonoidPowDef))
								a.Show(
									"the empty determinant and the constant coefficient both equal one",
									ByArith(given, empty, emptySize, emptySign, At(determinant.DeterminantIdentity.Read(R), d)))
							})
						a.Otherwise(
							"put the coefficient column in the last position",
							func(a *Argument, positiveSize Fact) {
								lastPosition := a.Have(
									"the final position is active and has successor d",
									"d - 1 < d ∧ suc(d - 1) = d",
									ByArith(positiveSize))
								a.Show(
									"the signed determinant at the final position gives the required coefficient",
									By(R, given, lastPosition, atLast, At(slideDet, ring, d, p, a.TermAs[Nat]("d - 1"))))
							})
					}))))
	})
}
