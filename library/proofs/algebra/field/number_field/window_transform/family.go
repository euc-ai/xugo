package window_transform

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_cpow"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	_ "github.com/euc-ai/xugo/library/proofs/complex/laplace_transform"
	_ "github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/prime_distribution"
	_ "github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	_ "github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed window_transform.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/window_transform", familyCNF).WithCoerceDomain(
	complex_field.ComplexDomain).WithAbbrev(Abbrev{
	{Name: "lebesgueSets", Text: "{s:set(real) | lebesgue_measurable(s)}"},
})
