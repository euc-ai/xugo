package polar_coordinates

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed polar_coordinates.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"measure/product_coordinates/polar_coordinates", familyCNF).WithCoerceDomain(
	RealDomain)
