package momentum_compact

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/erh_comparison_defs"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed momentum_compact.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/momentum_compact", familyCNF).WithCoerceDomain(
	RealDomain)
