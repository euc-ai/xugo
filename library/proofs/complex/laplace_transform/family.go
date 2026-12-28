package laplace_transform

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	_ "github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	_ "github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed laplace_transform.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"complex/laplace_transform", familyCNF).WithCoerceDomain(
	complex_field.ComplexDomain).WithAbbrev(Abbrev{
	{Name: "lebesgueSets", Text: "{s:set(real) | lebesgue_measurable(s)}"},
})
