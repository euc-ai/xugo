package local_norm_index

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed local_norm_index.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/field/number_field/local_norm_index", familyCNF)
