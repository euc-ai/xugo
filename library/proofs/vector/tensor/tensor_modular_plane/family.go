package tensor_modular_plane

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_modular_plane.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/tensor_modular_plane", familyCNF).WithCoerceDomain(
	RealDomain)
