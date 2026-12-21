package linear_change

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed linear_change.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"measure/product_coordinates/linear_change", familyCNF).WithCoerceDomain(
	RealDomain)
