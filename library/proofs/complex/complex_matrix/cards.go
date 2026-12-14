package complex_matrix

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// RealifiedDeterminant — the real determinant of a complex matrix's realification is the
// squared modulus of its complex determinant.
var RealifiedDeterminant = realifiedDeterminantThm{family.Add(registry.ProofEntry{
	Name: "RealifiedDeterminant",
	Key:  "prop_f52e2e30a8043679",
	Deps: []registry.EntryLike{
		determinant.DeterminantMultiplicative,
		determinant.DeterminantTriangular,
	},
	Build: family.Card("∀k:num. ∀M:(num → num → complex). "+
		"    determinant(real_ring, "+
		"        2 * k, "+
		"        λi:num. λj:num. "+
		"            COND(nat_mod(i, 2) = 0, "+
		"                COND(nat_mod(j, 2) = 0, "+
		"                    re(M(nat_div(i, 2), nat_div(j, 2))), "+
		"                    -im(M(nat_div(i, 2), nat_div(j, 2)))), "+
		"                COND(nat_mod(j, 2) = 0, "+
		"                    im(M(nat_div(i, 2), nat_div(j, 2))), "+
		"                    re(M(nat_div(i, 2), nat_div(j, 2)))))) = "+
		"    |determinant(complex_ring, k, M)| ^ 2",
		"The realification interleaves coordinates, 2a the real and 2a+1 the imaginary part of the a-th "+
			"complex coordinate, so it is the matrix of z ↦ Mz on ℂ^k read as ℝ^(2k). Reduce M to triangular "+
			"form by complex row operations: each acts on the realification by a real matrix of determinant "+
			"|c|² for the scalar c it multiplies the determinant by (DeterminantMultiplicative). Then scale "+
			"each row a with M_aa ≠ 0 by the unit conj(M_aa)/|M_aa|, which leaves the realified determinant "+
			"unchanged and makes the diagonal real: the realification is then triangular with diagonal "+
			"|M_aa|, |M_aa| (DeterminantTriangular), and a zero diagonal entry makes both sides 0."),
	Reading: "The interleaved layout differs from the block layout [[re M, −im " +
		"M], [im M, re M]] by a permutation similarity, so the classical identity " +
		"holds as stated. At k = 0 both sides are the empty determinant, 1.",
})}

// HermitianPositiveInverse — a strictly positive definite Hermitian complex
// matrix has nonzero determinant and its cofactor inverse is a Hermitian
// two-sided inverse.
var HermitianPositiveInverse = hermitianPositiveInverseThm{family.Add(registry.ProofEntry{
	Name: "HermitianPositiveInverse",
	Key:  "prop_faee7bdf39847ed7",
	Deps: []registry.EntryLike{
		determinant.DeterminantZeroIffDependent,
		determinant.MatrixInverse,
		complex_field.FieldOn,
		complex_field.ComplexFieldRing,
		complex_field.ConjMul,
		complex_field.ConjAdd,
		complex_field.ConjOfReal,
		finite_sum.ModuleSumSwap,
	},
	Build: family.Card(Statement{
		Binders: "∀r:num. ∀H:(num → num → complex).",
		Hypotheses: []string{
			"matrix_over(complex_ring, r, H)",
			"complex_matrix_adjoint(H) = H",
			"∀v:(num → complex). " +
				"    (∃j:num. j < r ∧ v(j) ≠ complex_of_real(&0)) ⇒ " +
				"    &0 < " +
				"    re(module_sum(complex_add, " +
				"            complex_of_real(&0), " +
				"            {i:num | i < r}, " +
				"            λi:num. " +
				"                module_sum(complex_add, " +
				"                    complex_of_real(&0), " +
				"                    {j:num | j < r}, " +
				"                    λj:num. complex_conj(v(i)) * H(i, j) * v(j))))",
		},
		Conclusion: "determinant(complex_ring, r, H) ≠ complex_of_real(&0) ∧ " +
			"matrix_over(complex_ring, r, matrix_inverse(complex_field_ops, r, H)) ∧ " +
			"complex_matrix_adjoint(matrix_inverse(complex_field_ops, r, H)) = " +
			"matrix_inverse(complex_field_ops, r, H) ∧ " +
			"matrix_product(complex_ring, r, H, matrix_inverse(complex_field_ops, r, H)) = " +
			"matrix_identity(complex_ring, r) ∧ " +
			"matrix_product(complex_ring, r, matrix_inverse(complex_field_ops, r, H), H) = " +
			"matrix_identity(complex_ring, r)",
	},
		"If det(H) = 0 then DeterminantZeroIffDependent yields a nonzero vector v in ℂ^r "+
			"with Hv = 0, making ∑ conj(v_i) H_{ij} v_j = 0 and contradicting strict positivity. "+
			"With det(H) ≠ 0, determinant.MatrixInverse read at complex_field.FieldOn makes the "+
			"cofactor inverse matrix_inverse(complex_field_ops, r, H) a matrix over complex_ring "+
			"and a two-sided inverse of H. Taking the conjugate transpose of H·H⁻¹ = I using H* "+
			"= H gives (H⁻¹)*·H = I, and multiplying on the right by H⁻¹ yields (H⁻¹)* = H⁻¹."),
	Reading: "Covers M*M + (I − P) for an injective bundle map on a Hermitian " +
		"projection P (giving V = H⁻¹M*), E*E + (I − E)*(I − E) for orthogonalizing " +
		"an idempotent E, W*W for close projections, and positive combinations φ₁²P " +
		"+ φ₂²σ*σ + (I − P). At r = 0 all clauses hold vacuously with det = 1.",
})}
