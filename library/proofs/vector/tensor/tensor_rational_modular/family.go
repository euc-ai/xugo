package tensor_rational_modular

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_crossing"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_rational_modular.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"vector/tensor/tensor_rational_modular", familyCNF).WithCoerceDomain(
	RealDomain)
