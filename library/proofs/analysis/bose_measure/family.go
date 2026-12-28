package bose_measure

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed bose_measure.cnf.pb
var familyCNF []byte

// family is the family handle. The instance binds the components of a
// commutative ring to the real ring's, so a statement writes the dot product
// of two points of the plane as `⟪u, v⟫_2`.
var family = registry.NewFamily("analysis/bose_measure", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain)
