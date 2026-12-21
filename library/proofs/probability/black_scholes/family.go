// family.go — the black_scholes family manifest: the registry handle
// every member registers into and the family's shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=black_scholes.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=probability/black_scholes go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package black_scholes

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/probability/normal_distribution"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed black_scholes.cnf.pb
var familyCNF []byte

// family is the family handle. Its abbreviation table names the formula's
// d₁ and d₂ as functions of the stock price x and the time s to maturity,
// over the strike K, the rate r and the volatility σ each member binds.
var family = registry.NewFamily("probability/black_scholes", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "d1", Text: "λx:real. λs:real. (log(x / K) + (r + σ ^ 2 / &2) * s) / (σ * real_sqrt(s))"},
	{Name: "d2", Text: "λx:real. λs:real. (log(x / K) + (r - σ ^ 2 / &2) * s) / (σ * real_sqrt(s))"},
})
