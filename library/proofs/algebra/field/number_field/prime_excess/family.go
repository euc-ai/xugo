package prime_excess

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed prime_excess.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/prime_excess", familyCNF).WithCoerceDomain(
	RealDomain)
