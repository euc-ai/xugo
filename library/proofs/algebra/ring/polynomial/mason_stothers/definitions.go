// definitions.go — the Wronskian of two polynomials over a ring.

package mason_stothers

import (
	"github.com/euc-ai/xugo/library/registry"
)

// PolynomialWronskianDef — `polynomial_wronskian(p, q)`: the Wronskian
// p q' − p' q of two polynomials.
var PolynomialWronskianDef = polynomialWronskianDefThm{family.Define(registry.DefEntry{
	Name:     "PolynomialWronskianDef",
	Key:      "prop_c10b82d6c9c60f42",
	Const:    "polynomial_wronskian",
	Type:     "(A → A → A) → A → (A → A → A) → A → (A → A → A) → (num → A) → (num → A) → num → A",
	Implicit: []string{"add", "zero", "mul", "one", "sub"},
	Equations: []string{
		"∀add:(A → A → A). ∀zero:A. ∀mul:(A → A → A). ∀one:A. ∀sub:(A → A → A). ∀p q:(num → A). " +
			"    polynomial_wronskian(add, zero, mul, one, sub, p, q) = " +
			"    vec_sub(sub, " +
			"        polynomial_mul(add, zero, mul, p, polynomial_derivative(add, zero, mul, one, q)), " +
			"        polynomial_mul(add, zero, mul, polynomial_derivative(add, zero, mul, one, p), q))",
	},
})}
