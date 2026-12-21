package erh_comparison_defs

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed erh_comparison_defs.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/erh_comparison_defs", familyCNF).WithCoerceDomain(
	RealDomain)
