package relative_primes

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/local_ring"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed relative_primes.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/number_field_places/relative_primes", familyCNF).WithAbbrev(Abbrev{
	// The integers of E localized at the prime P of F, as a module restricted from ℂ over itself.
	{Name: "localizedModule", Text: "restrict_module(regular_module(complex_ring), " +
		"    nf_localized(F, E, P))"},
	// The weighted logarithm of z at the finite place P of K.
	{Name: "finiteLog", Text: "λz:complex. λP:set(complex). nf_weight(K, P) * nf_log_abs(K, P, z)"},
})
