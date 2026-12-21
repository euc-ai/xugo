package disk_euler

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed disk_euler.cnf.pb
var familyCNF []byte

// dart is a port of the map: a vertex paired with one of its port indices.
type dart = Prod[Nat, Nat]

var family = registry.NewFamily("relations/graph/port_map/disk_euler", familyCNF)
