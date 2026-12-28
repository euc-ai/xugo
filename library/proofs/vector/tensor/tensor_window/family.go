// family.go — the tensor_window family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package tensor_window

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/multivariate_rational_function"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	_ "github.com/euc-ai/xugo/library/proofs/analysis/bose_measure"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	_ "github.com/euc-ai/xugo/library/proofs/measure/density_measure"
	_ "github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	_ "github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	_ "github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	_ "github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	_ "github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	_ "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	_ "github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	_ "github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	_ "github.com/euc-ai/xugo/library/proofs/vector/dot"
	_ "github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	_ "github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/gauss_extension"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/price_average"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_window.cnf.pb
var familyCNF []byte

// family is the family handle. The instance binds the module chapters'
// components to the real ring's, so a statement here writes the dot product of
// two points of the plane as `⟪u, v⟫_2`; its statements write `&` for the
// embedding of the natural numbers into the real line.
var family = registry.NewFamily("vector/tensor/tensor_window", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain)
