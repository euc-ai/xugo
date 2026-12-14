package tensor_blocked_spectrum

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_blocked_spectrum.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"vector/tensor/tensor_blocked_spectrum", familyCNF).WithCoerceDomain(
	RealDomain)
