package digit_defs

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/erh_comparison_defs"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_read"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed digit_defs.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/digit_defs", familyCNF).WithCoerceDomain(RealDomain)
