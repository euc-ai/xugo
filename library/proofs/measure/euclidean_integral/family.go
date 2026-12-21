package euclidean_integral

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed euclidean_integral.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("measure/euclidean_integral", familyCNF).WithCoerceDomain(
	RealDomain)
