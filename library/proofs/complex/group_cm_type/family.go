// family.go — the group_cm_type family manifest: the registry handle every member
// registers into, and the family's one shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=group_cm_type.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=complex/group_cm_type go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package group_cm_type

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	_ "github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed group_cm_type.cnf.pb
var familyCNF []byte

// family is the family handle; the registered entry prefix is
// `group_cm_type.<Member>`. The domain is ℂ: `&` of a real is complex_of_real,
// and a bare `&n` is a real. The multiplicative monoid of ℂ is bound, so
// `z ^ n` is the complex power. The table names, over a group G and a
// character χ, the chosen element w with χ(w) of order q, the odd primes q up
// to k at which χ takes a value of order q, and a character summed over the
// kernel of χ.
var family = registry.NewFamily("complex/group_cm_type", familyCNF).WithCoerceDomain(
	complex_field.ComplexDomain).
	WithInstance(comm_monoid.CommMonoid, complex_field.MulMonoid).
	WithAbbrev(Abbrev{
		{Name: "orderWitness", Text: "λq:num. εh:A. h ∈ G.carrier ∧ χ(h) ^ q = &1 ∧ χ(h) ≠ &1"},
		{Name: "oddPrimes", Text: "λk:num. " +
			"    {q:num | q ≤ k ∧ nat_prime(q) ∧ q ≠ 2 ∧ (∃h:A. h ∈ G.carrier ∧ χ(h) ^ q = &1 ∧ χ(h) ≠ &1)}"},
		{Name: "kernelSum", Text: "λψ:(A → complex). Σ_{t∈group_kernel(&1, G.carrier, χ)} ψ(t)"},
	})
