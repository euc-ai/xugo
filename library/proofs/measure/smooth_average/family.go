package smooth_average

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed smooth_average.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("measure/smooth_average", familyCNF).WithCoerceDomain(RealDomain)
