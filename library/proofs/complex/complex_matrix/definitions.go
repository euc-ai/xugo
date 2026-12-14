// definitions.go — the conjugate transpose of a complex matrix.

package complex_matrix

import (
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexMatrixAdjointDef — `complex_matrix_adjoint(M)`: the conjugate
// transpose of a complex matrix, entry (i, j) equal to conj(M(j, i)).
var ComplexMatrixAdjointDef = complexMatrixAdjointDefThm{family.Define(registry.DefEntry{
	Name:  "ComplexMatrixAdjointDef",
	Key:   "prop_e055243716452c42",
	Const: "complex_matrix_adjoint",
	Type:  "(num → num → complex) → num → num → complex",
	Equations: []string{
		"∀M:(num → num → complex). ∀i j:num. complex_matrix_adjoint(M, i, j) = complex_conj(M(j, i))",
	},
	Reading: "The adjoint is taken at every index pair without reading a size. For a " +
		"matrix padded with zeros outside the r × r block, its adjoint is padded in the same way.",
})}
