// family.go — the unordered_sum family manifest: the registry handle every
// member registers into, and the family's one shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=unordered_sum.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=complex/unordered_sum go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package unordered_sum

import (
	_ "embed"

	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed unordered_sum.cnf.pb
var familyCNF []byte

// family is the family handle; the registered entry prefix is
// `unordered_sum.<Member>`. The domain is ℂ: `&` of a real is
// complex_of_real, and a bare `&n` is a real.
var family = registry.NewFamily("complex/unordered_sum", familyCNF).WithCoerceDomain(
	complex_field.ComplexDomain)
