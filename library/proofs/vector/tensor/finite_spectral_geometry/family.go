package finite_spectral_geometry

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed finite_spectral_geometry.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"vector/tensor/finite_spectral_geometry", familyCNF).WithCoerceDomain(
	RealDomain)
