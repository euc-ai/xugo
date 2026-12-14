package cyclic_zero_lift

import (
	_ "embed"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cyclic_zero_lift.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/field/number_field/cyclic_zero_lift", familyCNF)
