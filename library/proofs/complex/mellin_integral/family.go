package mellin_integral

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed mellin_integral.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("complex/mellin_integral", familyCNF).WithCoerceDomain(RealDomain)
