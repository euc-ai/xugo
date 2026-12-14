package tensor_height

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/chunk_boundary"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_blocked_spectrum"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_rational_modular"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_height.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/tensor_height", familyCNF).WithCoerceDomain(
	RealDomain)
