package tensor_reflection

import (
	. "github.com/euc-ai/xugo/library/authoring"

	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	_ "github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"

	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_reflection.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/tensor_reflection", familyCNF).WithCoerceDomain(
	RealDomain)
