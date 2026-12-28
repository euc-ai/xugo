package momentum_compact

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/erh_comparison_defs"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed momentum_compact.cnf.pb
var familyCNF []byte

// family is the family handle. The instance binds the module chapters'
// components to the real ring's, so a statement here writes the dot product of
// two points of the plane as `⟪u, v⟫_2`.
var family = registry.NewFamily("vector/tensor/momentum_compact", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain)
