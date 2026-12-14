package gaussian_width

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed gaussian_width.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("analysis/gaussian_width", familyCNF).WithCoerceDomain(RealDomain)
