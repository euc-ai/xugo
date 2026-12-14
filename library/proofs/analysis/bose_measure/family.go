package bose_measure

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed bose_measure.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("analysis/bose_measure", familyCNF).WithCoerceDomain(RealDomain)
