package metric_ultralimit

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_topology"
	_ "github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed metric_ultralimit.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("topology/metric_ultralimit", familyCNF).WithCoerceDomain(
	RealDomain)
