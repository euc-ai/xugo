package int_bounds

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/peano"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed int_bounds.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("iterate/int/int_bounds", familyCNF)
