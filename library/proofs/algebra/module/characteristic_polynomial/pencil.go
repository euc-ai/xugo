package characteristic_polynomial

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ReciprocalPencilOver — The entries of I − XP are polynomials of degree at most one, with zero padding outside the square.
var ReciprocalPencilOver = reciprocalPencilOverThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalPencilOver",
	Key:  "prop_d2b88d1d5e9080f3",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(R, n, P)",
		},
		Conclusion: "matrix_over(polynomial_ring(R), n, matrix_reciprocal_pencil(R, n, P))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		over Fact,
	) {
		ring := polynomial.PolynomialRingOn.Read(R)
		coefficients := a.Have(
			"the constant and linear coefficients belong to the base ring",
			"∀i j k:num. matrix_reciprocal_pencil(R, n, P, i, j, k) ∈ R.carrier",
			Simp(Fwd(matrixReciprocalPencilDef), Fwd(matrix.MatrixIdentityDef)),
			By(
				comm_ring.OneIn.Read(R),
				comm_ring.ZeroIn.Read(R),
				comm_ring.NegIn.Read(R),
				over,
				matrix.MatrixOverEntries.Read(R).At(n, P)))
		bounded := a.Have(
			"the coefficients vanish from degree two onward",
			"∀i j:num. vec⟨2⟩(R.zero, matrix_reciprocal_pencil(R, n, P, i, j))",
			Simp(Fwd(vec_space.VecDef), Fwd(matrixReciprocalPencilDef)),
			ByArith(over))
		entries := a.Have(
			"each entry is a polynomial",
			"∀i j:num. matrix_reciprocal_pencil(R, n, P, i, j) ∈ polynomial_ring(R).carrier",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				b.Do(Simp(Fwd(polynomial.PolynomialRingDef), Fwd(polynomial.PolynomialOverDef)))
				bound := b.Have(
					"two bounds the support of this entry",
					"∃N:num. vec⟨N⟩(R.zero, matrix_reciprocal_pencil(R, n, P, i, j))",
					Witness(b.TermAs[Nat]("2")),
					By(bounded.At(i, j)))
				b.Show(
					"the coefficients and their bound give polynomial membership",
					BySets(bound, coefficients.At(i, j)))
			}))
		padded := a.Have(
			"an exterior entry is the zero polynomial",
			"∀i j:num. n ≤ i ∨ n ≤ j ⇒ matrix_reciprocal_pencil(R, n, P, i, j) = polynomial_ring(R).zero",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				outside := b.Assume()
				b.Show(
					"every coefficient outside the matrix is zero",
					Funext(),
					Simp(Fwd(matrixReciprocalPencilDef), Fwd(polynomial.PolynomialRingDef), Fwd(vec_space.VecZeroDef)),
					By(outside, nat_order.NotLessThan))
			}))
		a.Show(
			"the pencil has polynomial entries and zero padding",
			By(
				padded,
				entries,
				matrix.MatrixOverEntries.Read(ring).At(
					n, a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)"))))
	}),
})}

// ReciprocalPencilAtOne — At one the entry δᵢⱼ − XPᵢⱼ evaluates to the corresponding entry of I − P.
var ReciprocalPencilAtOne = reciprocalPencilAtOneThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalPencilAtOne",
	Key:  "prop_a4ba62f0bcd06d33",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n:num. ∀P:(num → num → A). ∀i j:num.",
		Hypotheses: []string{
			"matrix_over(R, n, P)",
		},
		Conclusion: "polynomial_eval(matrix_reciprocal_pencil(R, n, P, i, j), R.one) = " +
			"matrix_sub(R, matrix_identity(R, n), P, i, j)",
	},
		func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			n *Expr[Nat],
			P *Arrow2[Nat, Nat, A],
			i, j *Expr[Nat],
			over Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			identityMatrix := a.Have(
				"the identity is a matrix over the ring",
				"matrix_over(R, n, matrix_identity(R, n))",
				By(matrix.MatrixIdentityOver.Read(R).At(n)),
			)
			matrixEntries := a.Have(
				"the matrix entries lie in the ring and vanish outside the square",
				"∀u v:num. P(u, v) ∈ R.carrier ∧ (¬(u < n ∧ v < n) ⇒ P(u, v) = R.zero)",
				By(over, matrix.MatrixOverEntries.Read(R).At(n, P), nat_order.NotLessThan),
			)
			identityEntries := a.Have(
				"the identity entries have the same padding",
				"∀u v:num. "+
					"    matrix_identity(R, n, u, v) ∈ R.carrier ∧ "+
					"    (¬(u < n ∧ v < n) ⇒ matrix_identity(R, n, u, v) = R.zero)",
				By(
					identityMatrix,
					matrix.MatrixOverEntries.Read(R).At(n, a.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, n)")),
					nat_order.NotLessThan),
			)
			negZero := a.Have(
				"the negative of zero is zero",
				"R.neg(R.zero) = R.zero",
				ByArith(R),
			)
			coefficients := a.Have(
				"each entry has a constant and a linear term",
				"∀k:num. "+
					"    matrix_reciprocal_pencil(R, n, P, i, j, k) = "+
					"    COND(k = 0, matrix_identity(R, n, i, j), COND(k = 1, R.neg(P(i, j)), R.zero))",
				By(
					At(matrixEntries, i, j),
					At(identityEntries, i, j),
					negZero,
					At(matrixReciprocalPencilDef.Inst[A](), ring, n, P, i, j)),
			)
			pastLinear := a.Have(
				"indices past one miss the two coefficients",
				"∀k:num. 2 ≤ k ⇒ k ≠ 0 ∧ k ≠ 1",
				Arith(),
				TrivialNormalized(),
			)
			short := a.Have(
				"the entry vanishes from degree two",
				"vec⟨2⟩(R.zero, matrix_reciprocal_pencil(R, n, P, i, j))",
				By(
					coefficients,
					pastLinear,
					At(
						vec_space.VecDef.Inst[A](),
						a.TermAs[A]("R.zero"),
						a.TermAs[Nat]("2"),
						a.TermAs[Fun[Nat, A]]("matrix_reciprocal_pencil(R, n, P, i, j)"))),
			)
			pencil := a.Have(
				"the pencil is a matrix over the polynomial ring",
				"matrix_over(polynomial_ring(R), n, matrix_reciprocal_pencil(R, n, P))",
				By(over, ReciprocalPencilOver.Read(R).At(n, P)),
			)
			polynomialEntry := a.Have(
				"the entry is a polynomial over the ring",
				"polynomial_over(R.zero, R.carrier, matrix_reciprocal_pencil(R, n, P, i, j))",
				By(
					pencil,
					matrix.MatrixOverEntries.Read(polynomial.PolynomialRingOn.Read(R)).At(
						n, a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)")),
					polynomial.PolynomialRingDef),
			)
			one := a.MemberOf[on.R](a.TermAs[A]("R.one"), comm_ring.OneIn.Read(R))
			value := a.Have(
				"evaluation at one reads the two nonzero coefficients",
				"polynomial_eval(matrix_reciprocal_pencil(R, n, P, i, j), R.one) = "+
					"matrix_reciprocal_pencil(R, n, P, i, j, 0) + matrix_reciprocal_pencil(R, n, P, i, j, 1) * R.one",
				By(
					polynomialEntry,
					short,
					polynomial_evaluation.EvalVecTwo.Read(R).At(
						a.TermAs[Fun[Nat, A]]("matrix_reciprocal_pencil(R, n, P, i, j)"), one)),
			)
			multiplyOne := a.Have(
				"the linear coefficient is unchanged by the factor one",
				"matrix_reciprocal_pencil(R, n, P, i, j, 1) * R.one = matrix_reciprocal_pencil(R, n, P, i, j, 1)",
				By(
					polynomialEntry,
					polynomial.PolynomialOverDef,
					comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(R)).AsFact().At(
						a.TermAs[A]("matrix_reciprocal_pencil(R, n, P, i, j, 1)"))),
			)
			oneNonzero := a.Have(
				"the linear and constant indices are distinct",
				"1 ≠ 0",
				Arith(),
				TrivialNormalized(),
			)
			a.Show(
				"the constant entry plus the negative matrix entry is the difference",
				By(
					oneNonzero,
					At(matrixEntries, i, j),
					At(identityEntries, i, j),
					At(coefficients, a.TermAs[Nat]("0")),
					At(coefficients, a.TermAs[Nat]("1")),
					multiplyOne,
					value,
					At(
						matrix.MatrixSubDef.Inst[A](), ring, a.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, n)"), P, i, j),
					comm_ring.SubAddNegOn.Read(R).AsFact().At(
						a.TermAs[A]("matrix_identity(R, n, i, j)"),
						a.TermAs[A]("P(i, j)"))),
			)
		}),
})}

// ReciprocalPolynomialAtZero — the reciprocal polynomial det(I − X·P) has
// constant term one: reading the constant coefficient of a polynomial is a
// ring homomorphism, the determinant commutes with it, and it carries the
// pencil to the identity matrix, whose determinant is one.
var ReciprocalPolynomialAtZero = reciprocalPolynomialAtZeroThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalPolynomialAtZero",
	Key:  "prop_fd5a06fdcef2988f",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(R, n, P)",
		},
		Conclusion: "matrix_reciprocal_polynomial(R, n, P, 0) = R.one",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		over Fact,
	) {
		atZero := a.Have(
			"evaluation at zero is a ring homomorphism",
			"ring_homomorphism(polynomial_ring(R), R, λp:(num → A). p(0))",
			BySets(
				comm_ring.ZeroIn.Read(R),
				polynomial_evaluation.EvalAtZero.Read(R),
				At(polynomial_evaluation.EvalHomomorphism.Read(R), a.TermAs[A]("R.zero")),
				ring_homomorphism.RingHomCongruence.At(
					a.TermAs[RingOps[Fun[Nat, A]]]("polynomial_ring(R)"),
					a.TermAs[RingOps[A]]("R"),
					a.TermAs[Fun[Fun[Nat, A], A]](
						"λp:(num → A). polynomial_eval(R.add, R.zero, R.mul, R.one, p, R.zero)"),
					a.TermAs[Fun[Fun[Nat, A], A]]("λp:(num → A). p(0)"))))
		identity := a.Have(
			"the constant matrix of the pencil is the identity",
			"(λi:num. λj:num. matrix_reciprocal_pencil(R, n, P, i, j, 0)) = matrix_identity(R, n)",
			Funext(),
			Simp(Fwd(matrixReciprocalPencilDef), Fwd(matrix.MatrixIdentityDef)),
			By(nat_order.NotLessThan))
		a.Show(
			"evaluation of the determinant at zero gives one",
			Simp(Fwd(MatrixReciprocalPolynomialDef)),
			By(
				over,
				ReciprocalPencilOver.Read(R).At(n, P),
				identity,
				determinant.DeterminantRingMap.Read(atZero).At(
					n,
					a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)")),
				determinant.DeterminantIdentity.Read(R).At(n)))
	}),
})}

// ReciprocalPolynomialAtOne — The value of the reciprocal polynomial at one is det(I − P).
var ReciprocalPolynomialAtOne = reciprocalPolynomialAtOneThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalPolynomialAtOne",
	Key:  "prop_31653f7c31639dd9",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(R, n, P)",
		},
		Conclusion: "polynomial_eval(matrix_reciprocal_polynomial(R, n, P), R.one) = " +
			"determinant(R, n, matrix_sub(R, matrix_identity(R, n), P))",
	},
		func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			n *Expr[Nat],
			P *Arrow2[Nat, Nat, A],
			over Fact,
		) {
			one := a.MemberOf[on.R](a.TermAs[A]("R.one"), comm_ring.OneIn.Read(R))
			evaluation := a.Have(
				"evaluation at one is a polynomial ring homomorphism",
				"ring_homomorphism(polynomial_ring(R), R, λp:(num → A). polynomial_eval(p, R.one))",
				By(polynomial_evaluation.EvalHomomorphism.Read(R).At(one)),
			)
			pencil := a.Have(
				"the pencil is a matrix over the polynomial ring",
				"matrix_over(polynomial_ring(R), n, matrix_reciprocal_pencil(R, n, P))",
				By(over, ReciprocalPencilOver.Read(R).At(n, P)),
			)
			entries := a.Have(
				"evaluating each pencil entry gives the difference from the identity",
				"(λi:num. λj:num. polynomial_eval(matrix_reciprocal_pencil(R, n, P, i, j), R.one)) = "+
					"matrix_sub(R, matrix_identity(R, n), P)",
				Funext(),
				StripQuant(),
				By(over, ReciprocalPencilAtOne.Read(R)),
			)
			a.Show(
				"the determinant commutes with the evaluation homomorphism",
				By(
					evaluation,
					pencil,
					entries,
					determinant.DeterminantRingMap.Read(evaluation).At(
						n,
						a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)")),
					MatrixReciprocalPolynomialDef.At(a.TermAs[RingOps[A]]("R"), n, P)),
			)
		}),
})}
