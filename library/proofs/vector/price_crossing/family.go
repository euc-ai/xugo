package price_crossing

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed price_crossing.cnf.pb
var familyCNF []byte

// family is the family handle. Its table names the terms its statements
// share:
//
//   - `«Z»(n, b)`: the partition function at inverse temperature b of the
//     occupation states below n, the sum over the sets S of levels below n
//     of exp(−b·Σ_{i∈S} (i + 1/2));
//   - `«A»`: the area under the level weight log(1 + e^{−x}) over x ≥ 0.
var family = registry.NewFamily("vector/price_crossing", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "Z", Text: "λn:num. λb:real. Σ_{S∈fock_cut(n)} exp(-b * Σ_{i∈S} (&i + &1 / &2))"},
	{Name: "A", Text: "lebesgue_integral(λx:real. COND(&0 ≤ x, log(&1 + exp(-x)), &0))"},
})
