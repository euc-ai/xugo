package real_dyadic

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed real_dyadic.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("real/real_dyadic", familyCNF).WithCoerceDomain(RealDomain)
