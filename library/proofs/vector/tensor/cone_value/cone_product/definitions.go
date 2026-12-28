// definitions.go — the product of two contexts, `cone_product(K, C, D)`: the variables of C and
// then of D, their legs side by side, and at a pair of assignments the two bodies side by side.

package cone_product

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeProductDef — the product of two separate contexts: the variables of
// C followed by those of D, each with its alphabet and sector, the legs of
// C followed by those of D at their sites, and at an assignment the body
// of C at its part beside the body of D at its part.
var ConeProductDef = coneProductDefThm{family.Define(registry.DefEntry{
	Name:  "ConeProductDef",
	Key:   "prop_e3818e3b64bd5536",
	Const: "cone_product",
	Type:  "field_ops(A) → cone_context(A) → cone_context(A) → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C D:cone_context(A). " +
			"    cone_product(K, C, D) = " +
			"    cone_context_of(C.arity + D.arity, " +
			"        λi:num. COND(i < C.arity, C.alphabet(i), D.alphabet(i - C.arity)), " +
			"        λi:num. COND(i < C.arity, C.sector(i), D.sector(i - C.arity)), " +
			"        C.legs + D.legs, " +
			"        λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)), " +
			"        λx:(num → num). " +
			"            site_juxtapose(field_ring(K), " +
			"                C.legs, " +
			"                C.body(λi:num. COND(i < C.arity, x(i), 0)), " +
			"                D.body(λi:num. x(C.arity + i))))",
	},
})}
