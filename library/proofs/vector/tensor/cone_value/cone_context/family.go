// family.go — the cone_context family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package cone_context

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cone_context.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding of
// the natural numbers into the real line, and its table names the body of a
// context C at an assignment x truncated at the level n.
var family = registry.NewFamily(
	"vector/tensor/cone_value/cone_context", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "truncated", Text: "λn:num. λx:(num → num). site_truncate(field_ring(K), n, C.body(x))"},
})
