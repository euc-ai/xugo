package tensor_mean_width

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/polar_coordinates"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_mean_width.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/tensor_mean_width", familyCNF).WithCoerceDomain(
	RealDomain)
