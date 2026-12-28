// family.go — the cone_tap_bound family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package cone_tap_bound

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cone_tap_bound.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding
// of the natural numbers into the real line; the instance binds the module
// chapters' components to the real ring's, so the dot product of two points of
// the plane reads `⟪u, v⟫_2`.
var family = registry.NewFamily("vector/tensor/cone_value/cone_tap_bound", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain)
