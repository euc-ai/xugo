package cyclic_reciprocity

import (
	_ "embed"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cyclic_reciprocity.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/field/number_field/cyclic_reciprocity", familyCNF)
