package balanced_monoid

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	_ "github.com/euc-ai/xugo/library/proofs/real/rational"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed balanced_monoid.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/group/balanced_monoid", familyCNF)
