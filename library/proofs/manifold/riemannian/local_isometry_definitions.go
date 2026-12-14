// A local isometry compares two orthonormal frames through its coordinate Jacobian.

package riemannian

import (
	"github.com/euc-ai/xugo/library/registry"
)

var localIsometryFrameChangeDef = localIsometryFrameChangeDefThm{family.Define(registry.DefEntry{
	Name:  "localIsometryFrameChangeDef",
	Key:   "prop_4b2d33c7ead0ca1c",
	Const: "riemannian_isometry_frame_change",
	Type: "num → " +
		"set(num → real) → " +
		"((num → real) → num → real) → " +
		"((num → real) → num → num → real) → " +
		"((num → real) → num → num → real) → " +
		"((num → real) → num → num → real) → " +
		"(num → num → (num → real) → (num → num → real) → real)",
	Dimensions: []string{"n"},
	Reading: "For a smooth local isometry τ from U₁ to U₂ with Jacobian J and orthonormal " +
		"frames E₁, E₂, this zero-form matrix is H = (J E₁)-transpose G₂(τ) E₂(τ) normalized on U₁. " +
		"Taking τ to be the identity, an open inclusion, or a chart transition unifies same-chart " +
		"frame changes, open-subset restrictions, and cross-chart overlap transformations.",
	Equations: []string{
		"∀n:num. " +
			"∀U:set(num → real). " +
			"∀τ:((num → real) → num → real). " +
			"∀G₂ E₁ E₂:((num → real) → num → num → real). " +
			"∀i j:num. " +
			"∀y:(num → real). " +
			"∀P:(num → num → real). " +
			"    riemannian_isometry_frame_change⟨n⟩(U, τ, G₂, E₁, E₂, i, j, y, P) = " +
			"    COND(i < n ∧ j < n ∧ y ∈ U, " +
			"        matrix_product(real_ring, " +
			"            n, " +
			"            transpose(matrix_product(real_ring, n, vec_jacobian_matrix⟨n, n⟩(τ, y), E₁(y))), " +
			"            matrix_product(real_ring, n, G₂(τ(y)), E₂(τ(y))), " +
			"            i, " +
			"            j), " +
			"        &0)",
	},
})}
