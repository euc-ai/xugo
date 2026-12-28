// family.go — the plane_sector family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package plane_sector

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed plane_sector.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding
// of the natural numbers into the real line; the instance binds the module
// chapters' components to the real ring's, so the dot product of two points of
// the plane reads `⟪u, v⟫_2`.
var family = registry.NewFamily("vector/tensor/plane_sector", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain)
