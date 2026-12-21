package tensor_envelope

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/chunk_boundary"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/modular_base"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_cube"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_envelope.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/tensor_envelope", familyCNF).WithCoerceDomain(
	RealDomain)
