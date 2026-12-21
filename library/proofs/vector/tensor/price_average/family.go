package price_average

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	_ "github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	_ "github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	_ "github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	_ "github.com/euc-ai/xugo/library/proofs/measure/radon_representation"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	_ "github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_topology"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	_ "github.com/euc-ai/xugo/library/proofs/topology/compact"
	_ "github.com/euc-ai/xugo/library/proofs/topology/countability"
	_ "github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	_ "github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	_ "github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	_ "github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	_ "github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed price_average.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/price_average", familyCNF).WithCoerceDomain(
	RealDomain)
