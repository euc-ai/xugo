// definitions.go — the numerator of the zeta function of a curve as a
// polynomial with integer coefficients, and its companion matrix, an
// integer matrix of size twice the genus.

package numerator_companion

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/characteristic_polynomial"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/curve_point_count"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/curve_zeta"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	_ "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	_ "github.com/euc-ai/xugo/library/proofs/vector/determinant"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CurveIntegerNumeratorDef — The numerator of the zeta function of a curve with its coefficients read as integers.
var CurveIntegerNumeratorDef = curveIntegerNumeratorDefThm{family.Define(registry.DefEntry{
	Name:  "CurveIntegerNumeratorDef",
	Key:   "prop_2cef1ac716167cc6",
	Const: "curve_integer_numerator",
	Type:  "ring_ops(A) → set(A) → set(A) → set(A) → set(A) → num → int",
	Equations: []string{
		"∀R:ring_ops(A). ∀k A₀ A₁ A₀₁:set(A). ∀n:num. " +
			"    curve_integer_numerator(R, k, A₀, A₁, A₀₁, n) = " +
			"    int_of_real(curve_zeta_numerator(R, k, A₀, A₁, A₀₁, n))",
	},
	Reading: "int_of_real inverts the embedding of the integers on its image and is " +
		"unspecified elsewhere, so the coefficient is the right one where the real coefficient is an " +
		"integer, which for a smooth curve over a finite field is curve_zeta.ZetaNumeratorRationality.",
})}

// CurveNumeratorMatrixDef — The companion matrix of the integer numerator, of size twice the genus.
var CurveNumeratorMatrixDef = curveNumeratorMatrixDefThm{family.Define(registry.DefEntry{
	Name:  "CurveNumeratorMatrixDef",
	Key:   "prop_8dee663984c753a0",
	Const: "curve_numerator_matrix",
	Type:  "ring_ops(A) → set(A) → set(A) → set(A) → set(A) → num → num → int",
	Equations: []string{
		"∀R:ring_ops(A). ∀k A₀ A₁ A₀₁:set(A). " +
			"    curve_numerator_matrix(R, k, A₀, A₁, A₀₁) = " +
			"    companion_matrix(int_ring, " +
			"        2 * curve_genus(R, k, A₀, A₁, A₀₁), " +
			"        curve_integer_numerator(R, k, A₀, A₁, A₀₁))",
	},
	Deps: []registry.EntryLike{CurveIntegerNumeratorDef},
	Reading: "An integer matrix built from the zeta function alone: its reciprocal " +
		"characteristic polynomial is the numerator, so it has the eigenvalues a Frobenius " +
		"has, and no Frobenius enters its definition. At genus zero it is the empty matrix.",
})}
