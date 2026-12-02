// definitions.go — the n-th cyclotomic polynomial of a field.

package cyclotomic

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CyclotomicPolynomialDef — the n-th cyclotomic polynomial of a field L:
// the product of x − z over the elements z of L whose multiplicative
// order is n.
var CyclotomicPolynomialDef = cyclotomicPolynomialDefThm{family.Define(registry.DefEntry{
	Name:  "CyclotomicPolynomialDef",
	Key:   "prop_9e82853b9e983a09",
	Const: "cyclotomic_polynomial",
	Type:  "field_ops(A) → num → (num → A)",
	Equations: []string{
		"∀L:field_ops(A). ∀n:num. " +
			"    cyclotomic_polynomial(L, n) = " +
			"    module_sum(polynomial_mul(L.add, L.zero, L.mul), " +
			"        basis_vector(L.zero, L.one, 0), " +
			"        «primitive», " +
			"        λz:A. " +
			"            vec_sub(L.sub, " +
			"                basis_vector(L.zero, L.one, 1), " +
			"                vec_scalar_mul(L.mul, z, basis_vector(L.zero, L.one, 0))))",
	},
	Reading: "The product runs over the primitive n-th roots of unity that L holds. When L " +
		"holds an element of order n, it holds φ(n) of them, its powers to the exponents prime to " +
		"n, and the product is the cyclotomic polynomial Φₙ with coefficients read in L. A field " +
		"holding none — one whose characteristic divides n, or too small a finite field — gives the " +
		"empty product 1: holding one element of order n, a field holds all φ(n), so the product is " +
		"the empty one or the full one, never a part. For n = 0 the set holds 0 and the elements of " +
		"infinite order, and the product is no cyclotomic polynomial; the theorems take 0 < n.",
})}
