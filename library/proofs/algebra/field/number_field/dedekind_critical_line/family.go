package dedekind_critical_line

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/complex/prime_tauberian"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed dedekind_critical_line.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/dedekind_critical_line", familyCNF).WithCoerceDomain(
	RealDomain)
