package norm_index_bounds

import (
	_ "embed"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed norm_index_bounds.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/field/number_field/norm_index_bounds", familyCNF)
