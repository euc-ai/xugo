package holomorphic_integral

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	_ "github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	_ "github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	_ "github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed holomorphic_integral.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("complex/holomorphic_integral", familyCNF)
