package valuation_ring

import (
	_ "embed"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed valuation_ring.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/field/valuation_ring", familyCNF)
