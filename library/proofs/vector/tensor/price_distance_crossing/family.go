package price_distance_crossing

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed price_distance_crossing.cnf.pb
var familyCNF []byte

// family is the family handle. The chapter has no table of its own: the
// one theorem names its terms in its own abbreviations.
var family = registry.NewFamily("vector/tensor/price_distance_crossing", familyCNF).
	WithCoerceDomain(RealDomain)
