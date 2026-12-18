package tensor_adelic

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/price_average"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_adelic.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/tensor_adelic", familyCNF).WithCoerceDomain(
	RealDomain)
