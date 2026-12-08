package characteristic_polynomial

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// ReciprocalPolynomialBasisFree — The reciprocal polynomial of an endomorphism of a finite free module, and the traces of its powers, are those of its matrix in any basis.
var ReciprocalPolynomialBasisFree = reciprocalPolynomialBasisFreeThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalPolynomialBasisFree",
	Key:  "prop_1c592ad4516aeccb",
	Deps: []registry.EntryLike{
		polynomial.PolynomialRingOn,
		linear_determinant.BasisChangeInverse,
		linear_determinant.BasisChangeMatrixOver,
		linear_determinant.ModuleBasisMatrixAsChange,
		determinant.DeterminantChangeBasis,
		determinant.DeterminantIdentity,
		determinant.DeterminantInCarrier,
		ReciprocalPolynomialAtZero,
		module_dimension.TraceFromBasis,
		module_dimension.IndexedImageCoordinates,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀f:(B → B). ∀n:num. ∀e:(num → B).",
		Hypotheses: []string{
			"module_homomorphism(R, M, M, f)",
			"indexed_module_basis(R, M, n, e)",
		},
		Conclusion: "module_reciprocal_polynomial(R, M, f) = " +
			"matrix_reciprocal_polynomial(R, n, «matrixOfF») ∧ " +
			"matrix_over(R, n, «matrixOfF») ∧ " +
			"polynomial_over(R.zero, R.carrier, module_reciprocal_polynomial(R, M, f)) ∧ " +
			"module_reciprocal_polynomial(R, M, f, 0) = R.one ∧ " +
			"vec⟨suc(n)⟩(R.zero, module_reciprocal_polynomial(R, M, f)) ∧ " +
			"(∀m:num. module_trace(R, M, function_iterate(f, m)) = «powerTraces»(R, n, «matrixOfF», m))",
		Abbrev: Abbrev{
			{Name: "matrixOfF", Text: "module_basis_matrix(R, M, n, e, f)"},
		},
	},
		"The matrix of f in a second basis of the same length is Q·P·Q⁻¹ for the change matrix Q "+
			"(BasisChangeInverse), and the pencil I − X·(Q·P·Q⁻¹) is Q·(I − X·P)·Q⁻¹ over the "+
			"polynomial ring, a commutative ring by PolynomialRingOn, so DeterminantChangeBasis there "+
			"gives the same polynomial. Two bases have the same length over a nonzero commutative "+
			"ring: the padded change matrices are inverse to each other, and a product of a matrix "+
			"with a zero row has determinant zero; over the zero ring every polynomial in sight is "+
			"zero. The constant term is one by ReciprocalPolynomialAtZero, and each entry of the "+
			"pencil has degree at most one. The matrix of a composite is the product of the matrices, "+
			"by expanding the image of a basis member, so the matrix of the m-th iterate is the m-th "+
			"power, and the trace of a map is the diagonal sum of its matrix by TraceFromBasis."),
	Reading: "The module is free of rank n through the basis e, and R is commutative " +
		"through module_homomorphism. At m = 0 the iterate is the identity, whose trace " +
		"is n times the one of R. The equal length of two bases over a commutative ring " +
		"is not stated in the corpus beyond fields and is part of this card's proof.",
})}
