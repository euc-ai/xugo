package tensor_family

import (
	_ "embed"

	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_family.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/tensor_family", familyCNF)
