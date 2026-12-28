package tensor_mean_width

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/polar_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_mean_width.cnf.pb
var familyCNF []byte

// family is the family handle. The chapter's plane is ℝ²: the instance binds the module
// chapters' components to the real ring's, so a statement here writes the dot product of two
// points of the plane as `⟪u, v⟫_2`, their difference as `u - v` and a multiple as `r • u`; a
// numeral no operand anchors is a real one. The table names the terms its statements share.
var family = registry.NewFamily("vector/tensor/tensor_mean_width", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		// The projection of a point u on the direction at the angle t, u(0)·cos t + u(1)·sin t.
		{Name: "projection", Text: "λu:(num → real). λt:real. u(0) * cos(t) + u(1) * sin(t)"},
		// The support of S along the circle of directions, read at the angle t.
		{Name: "angularSupport", Text: "λS:set(num → real). λt:real. plane_support(S, polar_direction(t))"},
	})
