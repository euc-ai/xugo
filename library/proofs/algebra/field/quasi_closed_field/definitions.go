// definitions.go — the quasi-algebraically closed fields: every form in
// more variables than its degree has a nontrivial zero.

package quasi_closed_field

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/homogeneous_polynomial"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// QuasiClosedFieldDef — A field over which every form of positive degree in more variables than its degree has a nontrivial zero.
var QuasiClosedFieldDef = quasiClosedFieldDefThm{family.Define(registry.DefEntry{
	Name:  "QuasiClosedFieldDef",
	Key:   "prop_bfe4fe3b8672877e",
	Const: "quasi_closed_field",
	Type:  "field_ops(A) → bool",
	Equations: []string{
		"∀F:field_ops(A). " +
			"    quasi_closed_field(F) ⇔ " +
			"    (∀n d:num. ∀P:((num → num) → A). " +
			"        0 < d ∧ d ≤ n ∧ homogeneous_polynomial(field_ring(F), n, d, P) ⇒ " +
			"        (∃x:(num → A). " +
			"            (∀i:num. i ≤ n ⇒ x(i) ∈ F.carrier) ∧ " +
			"            (∃i:num. i ≤ n ∧ x(i) ≠ F.zero) ∧ " +
			"            polynomial_value(field_ring(F), P, x) = F.zero))",
	},
	Reading: "The property C₁. A form of homogeneous_polynomial(R, n, d, P) is in the " +
		"variables 0, …, n, so it has n + 1 of them and d ≤ n says the variables outnumber " +
		"the degree. The degree is positive: a nonzero constant has no zero. The zero " +
		"polynomial is a form of every degree and every point is a zero of it. The predicate " +
		"does not ask F to be a field; a subfield K of M enters as restrict_field(M, K).",
})}
