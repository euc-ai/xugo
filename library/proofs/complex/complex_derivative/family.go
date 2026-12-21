// family.go — the complex_derivative family manifest: the registry handle
// every member registers into, and the family's one shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=complex_derivative.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=complex/complex_derivative go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package complex_derivative

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed complex_derivative.cnf.pb
var familyCNF []byte

// family is the family handle; the registered entry prefix is
// `complex_derivative.<Member>`. The domain is ℂ: `&` of a real is
// complex_of_real, and a bare `&n` is a real. The multiplicative monoid of
// ℂ is bound, so `z ^ n` is the complex power.
var family = registry.NewFamily("complex/complex_derivative", familyCNF).WithCoerceDomain(
	complex_field.ComplexDomain).
	WithInstance(comm_monoid.CommMonoid, complex_field.MulMonoid)
