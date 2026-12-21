// family.go — the group_fourier family manifest: the registry handle every member
// registers into, and the family's one shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=group_fourier.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=complex/group_fourier go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package group_fourier

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	_ "github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed group_fourier.cnf.pb
var familyCNF []byte

// family is the family handle; the registered entry prefix is
// `group_fourier.<Member>`. The domain is ℂ: `&` of a real is complex_of_real,
// and a bare `&n` is a real.
var family = registry.NewFamily("complex/group_fourier", familyCNF).WithCoerceDomain(
	complex_field.ComplexDomain)
