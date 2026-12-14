package diagonal_host

import (
	. "github.com/euc-ai/xugo/library/authoring"

	_ "github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	_ "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/words/machine_word"

	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_int"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	_ "github.com/euc-ai/xugo/library/proofs/words/signed_word"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed diagonal_host.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/diagonal_host", familyCNF).WithCoerceDomain(
	RealDomain)
