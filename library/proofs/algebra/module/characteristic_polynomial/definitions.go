// definitions.go — the reciprocal characteristic polynomial det(I − X·P)
// of a matrix, as a determinant over the polynomial ring, and of an
// endomorphism of a finite free module; and the companion matrix of a
// polynomial with constant term one.

package characteristic_polynomial

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/vector/determinant"
	_ "github.com/euc-ai/xugo/library/proofs/vector/matrix"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// matrixReciprocalPencilDef — The matrix I − X·P with its entries read as polynomials: the coefficient at m of the entry at (i, j).
var matrixReciprocalPencilDef = matrixReciprocalPencilDefThm{family.Define(registry.DefEntry{
	Name:  "matrixReciprocalPencilDef",
	Key:   "prop_f8fb2f59e91aeba5",
	Const: "matrix_reciprocal_pencil",
	Type:  "ring_ops(A) → num → (num → num → A) → num → num → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀P:(num → num → A). ∀i j m:num. " +
			"    matrix_reciprocal_pencil(R, n, P, i, j, m) = " +
			"    COND(i < n ∧ j < n, " +
			"        COND(m = 0, matrix_identity(R, n, i, j), COND(m = 1, R.neg(P(i, j)), R.zero)), " +
			"        R.zero)",
	},
	Reading: "The entry at (i, j) is the polynomial δ(i, j) − P(i, j)·X inside " +
		"the n by n block and the zero polynomial outside it, so the pencil is a matrix " +
		"over the polynomial ring whenever the entries of P in the block lie in the ring.",
})}

// MatrixReciprocalPolynomialDef — The reciprocal characteristic polynomial det(I − X·P) of an n by n matrix.
var MatrixReciprocalPolynomialDef = matrixReciprocalPolynomialDefThm{family.Define(registry.DefEntry{
	Name:  "MatrixReciprocalPolynomialDef",
	Key:   "prop_30371a1ad4b91782",
	Const: "matrix_reciprocal_polynomial",
	Type:  "ring_ops(A) → num → (num → num → A) → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀P:(num → num → A). " +
			"    matrix_reciprocal_polynomial(R, n, P) = " +
			"    determinant(polynomial_ring(R), n, matrix_reciprocal_pencil(R, n, P))",
	},
	Deps: []registry.EntryLike{matrixReciprocalPencilDef},
	Reading: "A polynomial is its sequence of coefficients, and the determinant " +
		"is taken in the polynomial ring. It is the characteristic polynomial with its " +
		"coefficients reversed: constant term one, and the product of the 1 − λ·X over " +
		"the eigenvalues λ where those exist. At n = 0 it is the constant polynomial one.",
})}

// ModuleReciprocalPolynomialDef — The reciprocal characteristic polynomial of an endomorphism of a finite free module: that of its matrix in a basis.
var ModuleReciprocalPolynomialDef = moduleReciprocalPolynomialDefThm{family.Define(registry.DefEntry{
	Name:  "ModuleReciprocalPolynomialDef",
	Key:   "prop_36784e44159f0400",
	Const: "module_reciprocal_polynomial",
	Type:  "ring_ops(A) → module_ops(A, B) → (B → B) → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀M:module_ops(A, B). ∀f:(B → B). " +
			"    module_reciprocal_polynomial(R, M, f) = " +
			"    εp:(num → A). ∃n:num. ∃e:(num → B). " +
			"        indexed_module_basis(R, M, n, e) ∧ " +
			"        p = matrix_reciprocal_polynomial(R, n, module_basis_matrix(R, M, n, e, f))",
	},
	Deps: []registry.EntryLike{MatrixReciprocalPolynomialDef},
	Reading: "A choice over the indexed bases, as module_determinant is. For a " +
		"module with no finite basis the value is unspecified; that every basis gives " +
		"the same polynomial is a theorem of an endomorphism over a commutative ring.",
})}

// CompanionMatrixDef — The d by d companion matrix of a polynomial p with constant term one and degree at most d, whose reciprocal characteristic polynomial is p.
var CompanionMatrixDef = companionMatrixDefThm{family.Define(registry.DefEntry{
	Name:  "CompanionMatrixDef",
	Key:   "prop_ab9d80c53ec7f171",
	Const: "companion_matrix",
	Type:  "ring_ops(A) → num → (num → A) → num → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀d:num. ∀p:(num → A). ∀i j:num. " +
			"    companion_matrix(R, d, p, i, j) = " +
			"    COND(i < d ∧ j < d, COND(j + 1 = d, R.neg(p(d - i)), COND(i = j + 1, R.one, R.zero)), R.zero)",
	},
	Reading: "Ones stand below the diagonal and the last column holds −p(d), …, −p(1) " +
		"from the top row down: the companion matrix of the monic polynomial X^d + p(1)·X^(d−1) " +
		"+ … + p(d). The definition reads p only at 1, …, d. At d = 0 it is the empty matrix.",
})}
