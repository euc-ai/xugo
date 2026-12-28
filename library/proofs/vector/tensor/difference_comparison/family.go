// family.go — the difference_comparison family manifest: the registry handle
// every member registers into and the family's recorded CNF cache.

package difference_comparison

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/two_slot_length"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	_ "github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_pow"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_array"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed difference_comparison.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding
// of the natural numbers into the real line. The chapter's table names the
// mean value of a test at a prime of the coefficient field, «mean»(W, T), in
// the comparison system whose means are Ψ along the ultrafilter V, and the
// dilation at which the marker top of a test stands at 4 · log q / q, «old
// dilation»(G, q), the one a large prime q of the old markers reads the test
// at.
var family = registry.NewFamily("vector/tensor/difference_comparison", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "mean", Text: "λW:set(complex). λT:window_test. " +
		"    Ψ(W, λZ:(num → window_system(num)). window_test_value(V, Z, T))"},
	{Name: "old dilation", Text: "λG:num. λq:num. &4 * log(&q) / (&q * calibration_marker_top(G))"},
})
