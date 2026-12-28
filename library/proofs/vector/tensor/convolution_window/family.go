// family.go — the convolution_window family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package convolution_window

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_int"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_inverse_trigonometry"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	_ "github.com/euc-ai/xugo/library/proofs/vector/dot"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/price_average"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed convolution_window.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding
// of the natural numbers into the real line.
var family = registry.NewFamily("vector/tensor/convolution_window", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	// The two blocks of variables, their convolution and the projection to bidegree (a, b).
	{Name: "convVars", Text: "{r:num | r < 2 * k}"},
	{Name: "convDiag", Text: "λm:num. {i:num | i < k ∧ i ≤ m ∧ m - i < k}"},
	// The input list includes depth s as a guard. Both price comparisons use
	// the same increment for the output queries at the preceding s depths.
	{Name: "convField", Text: "λi:D. window_field(S, i)"},
	{Name: "bigrade", Text: "λr s:num. " +
		"    {ν:num → num | ν ∈ monomials(«convVars») ∧ Σ_{i<k} ν(i) = r ∧ Σ_{i<k} ν(k + i) = s}"},
})
