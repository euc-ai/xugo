// family.go — the numbered_words family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package numbered_words

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed numbered_words.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding
// of the natural numbers into the real line.
var family = registry.NewFamily("vector/tensor/numbered_words", familyCNF).WithCoerceDomain(
	RealDomain)
