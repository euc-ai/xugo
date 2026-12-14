package frobenius_primes

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/erh_comparison_defs"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed frobenius_primes.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/frobenius_primes", familyCNF).WithCoerceDomain(
	RealDomain)
