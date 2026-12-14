package diagonal_scale

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	_ "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed diagonal_scale.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/diagonal_scale", familyCNF)
