// family.go — the cone_tap family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package cone_tap

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cone_tap.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding of
// the natural numbers into the real line, and its table names the body of a
// context C at an assignment x truncated at the level n, and the labels and the
// word a tap of a value f on a context X sets on its one leg.
var family = registry.NewFamily("vector/tensor/cone_value/cone_tap", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "truncated", Text: "λn:num. λx:(num → num). site_truncate(field_ring(K), n, C.body(x))"},
	// The labels of the tap's one leg: those of f's values on the assignments of X; the empty
	// label past it.
	{Name: "tapLabels", Text: "λX:cone_context(A). λf:((num → num) → num). λj:num. " +
		"    COND(j = 0, {number_label(f(y)) | y | y ∈ cone_assignments(X)}, {λk:num. 0})"},
	// The word the tap sets beside the body at the assignment x: the label of f(x) on its one leg.
	{Name: "tapWord", Text: "λX:cone_context(A). λf:((num → num) → num). λx:(num → num). " +
		"    site_word(field_ring(K), " +
		"        «tapLabels»(X, f), " +
		"        λj:num. COND(j = 0, number_label(f(x)), λk:num. 0))"},
})
