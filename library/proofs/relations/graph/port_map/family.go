package port_map

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/relations/closure"
	_ "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_product"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed port_map.cnf.pb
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

var family = registry.NewFamily("relations/graph/port_map", familyCNF)
