// definitions.go — the definitions of one more tap: the context `cone_tap(K, C, f, b)` with one
// more leg at b carrying the label of the value f, and `cone_explicit_tap(K, C, f, a)`, a leg at a
// that reads f explicitly.

package cone_tap

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTapDef — a context with one more tap: a new leg at the site b that
// carries, at each assignment x, the one label of the number f(x), its
// labels being those of the values f takes.
var ConeTapDef = coneTapDefThm{family.Define(registry.DefEntry{
	Name:  "ConeTapDef",
	Key:   "prop_fbb9e27c7268f5c7",
	Const: "cone_tap",
	Type:  "field_ops(A) → cone_context(A) → ((num → num) → num) → (num → real) → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀f:((num → num) → num). ∀b:(num → real). " +
			"    cone_tap(K, C, f, b) = " +
			"    cone_context_of(C.arity, " +
			"        C.alphabet, " +
			"        C.sector, " +
			"        C.legs + 1, " +
			"        λj:num. COND(j < C.legs, C.site(j), b), " +
			"        λx:(num → num). " +
			"            site_juxtapose(field_ring(K), " +
			"                C.legs, " +
			"                C.body(x), " +
			"                site_word(field_ring(K), " +
			"                    λj:num. " +
			"                        COND(j = 0, " +
			"                            {number_label(f(y)) | y | y ∈ cone_assignments(C)}, " +
			"                            {λk:num. 0}), " +
			"                    λj:num. COND(j = 0, number_label(f(x)), λk:num. 0))))",
	},
})}

// ConeExplicitTapDef — the context C has an explicit tap of the value f at
// the site a: a leg at a on which the body at each assignment x carries
// the one label of the number f(x).
var ConeExplicitTapDef = coneExplicitTapDefThm{family.Define(registry.DefEntry{
	Name:  "ConeExplicitTapDef",
	Key:   "prop_732e503c1fd0c940",
	Const: "cone_explicit_tap",
	Type:  "field_ops(A) → cone_context(A) → ((num → num) → num) → (num → real) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀f:((num → num) → num). ∀a:(num → real). " +
			"    cone_explicit_tap(K, C, f, a) ⇔ " +
			"    ∃j:num. " +
			"        j < C.legs ∧ " +
			"        C.site(j) = a ∧ " +
			"        (∀x:(num → num). ∀y:(num → num → num). " +
			"            x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ y(j) = number_label(f(x)))",
	},
})}
