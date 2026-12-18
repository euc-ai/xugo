package valued_series

import (
	_ "embed"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed valued_series.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/field/valued_series", familyCNF)
