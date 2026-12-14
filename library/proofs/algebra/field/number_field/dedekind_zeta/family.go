package dedekind_zeta

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed dedekind_zeta.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/dedekind_zeta", familyCNF).WithCoerceDomain(
	RealDomain)
