package port_sparsity

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/peano"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed port_sparsity.cnf.pb
var familyCNF []byte

// dart is a port of the map: a vertex paired with one of its port indices.
type dart = Prod[Nat, Nat]

// dartSet is a set of darts, dartValues a real value at each dart, and
// dartMatrix a real coefficient for each pair of darts.
type (
	dartSet    = Set[dart]
	dartValues = Fun[dart, Real]
	dartMatrix = Fun2[dart, dart, Real]
)

var family = registry.NewFamily("relations/graph/port_map/port_sparsity", familyCNF)
