package lattice_poisson

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/complex/path_integral"
	_ "github.com/euc-ai/xugo/library/proofs/complex/unordered_sum"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed lattice_poisson.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("complex/lattice_poisson", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "lebesgueSets", Text: "{s:set(real) | lebesgue_measurable(s)}"},
})
