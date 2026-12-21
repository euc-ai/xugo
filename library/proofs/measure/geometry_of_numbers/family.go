package geometry_of_numbers

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_int"
	_ "github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed geometry_of_numbers.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("measure/geometry_of_numbers", familyCNF).WithCoerceDomain(
	RealDomain)
