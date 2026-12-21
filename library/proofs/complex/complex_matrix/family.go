// family.go — the complex_matrix family manifest: the registry handle every
// member registers into, and the family's one shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=complex_matrix.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=complex/complex_matrix go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package complex_matrix

import (
	_ "embed"

	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_ring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/determinant"
	_ "github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed complex_matrix.cnf.pb
var familyCNF []byte

// family is the family handle; the registered entry prefix is
// `complex_matrix.<Member>`. The domain is ℂ: `&` of a real is
// complex_of_real, and a bare `&n` is a real.
var family = registry.NewFamily("complex/complex_matrix", familyCNF).WithCoerceDomain(
	complex_field.ComplexDomain)
