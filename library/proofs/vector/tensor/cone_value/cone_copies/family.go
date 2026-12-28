// family.go — the cone_copies family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package cone_copies

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cone_copies.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding
// of the natural numbers into the real line, and its table names the part of
// an assignment x of copies of a context C that the copy i reads: the
// variables i·C.arity + j, j below C.arity, read as an assignment of C.
var family = registry.NewFamily("vector/tensor/cone_value/cone_copies", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "part", Text: "λi:num. λx:(num → num). λj:num. COND(j < C.arity, x(i * C.arity + j), 0)"},
})
