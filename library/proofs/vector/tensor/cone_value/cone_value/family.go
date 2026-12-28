// family.go — the cone_value family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package cone_value

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cone_value.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding of
// the natural numbers into the real line, and its table names the integral
// elements of a field K under ν, the negative of a valuation: zero and the
// elements where ν is at most zero, those of valuation at least zero; and the
// ring they form; the body of a context C at an assignment x truncated at the
// level n.
var family = registry.NewFamily("vector/tensor/cone_value/cone_value", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "integral", Text: "{ξ:A | ξ ∈ K.carrier ∧ (ξ = K.zero ∨ ν(ξ) ≤ &0)}"},
	{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
	{Name: "truncated", Text: "λn:num. λx:(num → num). site_truncate(field_ring(K), n, C.body(x))"},
})
