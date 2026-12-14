package pl_profiles

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed pl_profiles.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("analysis/pl_profiles", familyCNF).WithCoerceDomain(RealDomain)
