package tensor_reveal

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_reveal.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/tensor_reveal", familyCNF).WithCoerceDomain(
	RealDomain)
