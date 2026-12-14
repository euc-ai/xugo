package cat_comparison

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cat_comparison.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("topology/cat_comparison", familyCNF).WithCoerceDomain(RealDomain)
