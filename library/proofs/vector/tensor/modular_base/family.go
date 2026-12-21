package modular_base

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed modular_base.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"vector/tensor/modular_base", familyCNF).WithCoerceDomain(
	RealDomain)
