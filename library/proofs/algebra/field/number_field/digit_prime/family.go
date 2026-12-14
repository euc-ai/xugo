package digit_prime

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/erh_comparison_defs"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed digit_prime.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/field/number_field/digit_prime", familyCNF)
