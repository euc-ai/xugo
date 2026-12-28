// definitions.go — the chapter's definitional layer: the entropy of a value of a context, and N
// copies of a context side by side.

package cone_copies

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeEntropyDef — the entropy of the value f of a context: the Shannon
// entropy, with natural logarithms, of the law of f when every assignment
// is equally likely.
var ConeEntropyDef = coneEntropyDefThm{family.Define(registry.DefEntry{
	Name:  "ConeEntropyDef",
	Key:   "prop_9885d1a2901da08b",
	Const: "cone_entropy",
	Type:  "cone_context(A) → ((num → num) → num) → real",
	Equations: []string{
		"∀C:cone_context(A). ∀f:((num → num) → num). " +
			"    cone_entropy(C, f) = " +
			"    -Σ_{c∈image(f, cone_assignments(C))} &card({x:num → num | x ∈ cone_assignments(C) ∧ f(x) = c}) / " +
			"    &card(cone_assignments(C)) * " +
			"    log(&card({x:num → num | x ∈ cone_assignments(C) ∧ f(x) = c}) / &card(cone_assignments(C)))",
	},
})}

// ConeCopiesDef — n copies of the context C side by side: the product of n
// copies of C, the copy number c holding the variables c · C.arity + i and
// the legs c · C.legs + l.
var ConeCopiesDef = coneCopiesDefThm{family.Define(registry.DefEntry{
	Name:  "ConeCopiesDef",
	Key:   "prop_aa7751ec911a3a61",
	Const: "cone_copies",
	Type:  "field_ops(A) → cone_context(A) → num → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). " +
			"    cone_copies(K, C, 0) = " +
			"    cone_context_of(0, " +
			"        C.alphabet, " +
			"        C.sector, " +
			"        0, " +
			"        C.site, " +
			"        λx:(num → num). site_unit⟨A:A, B:num⟩(field_ring(K)))",
		"∀K:field_ops(A). ∀C:cone_context(A). ∀n:num. " +
			"    cone_copies(K, C, suc(n)) = cone_product(K, cone_copies(K, C, n), C)",
	},
	Reading: "The copies are independent: an assignment of the product is an " +
		"assignment of each copy, and its term is the product of their terms. With no copy " +
		"it is the context with no variable and no leg, whose one term is the unit tensor.",
})}
