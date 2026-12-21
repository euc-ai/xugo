package disk_value

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/words/machine_word"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed disk_value.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("relations/graph/port_map/disk_value", familyCNF).WithCoerceDomain(
	RealDomain)
