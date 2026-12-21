// family.go — the characteristic_polynomial family manifest: the registry
// handle every member registers into, and the family's ONE shared recorded
// CNF cache.
//
//	XUGO_RECORD_FAMILY=characteristic_polynomial.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/module/characteristic_polynomial go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package characteristic_polynomial

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed characteristic_polynomial.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// characteristic_polynomial/characteristic_polynomial.cnf.pb from the
// name's basename, and the registered entry prefix is
// `characteristic_polynomial.<Member>`. Its table names the sequence the
// chapter's trace statements are written over:
//
//   - `«powerTraces»(R, n, P)`: the traces of the powers of the n by n
//     matrix P over R, the m-th term tr(Pᵐ).
var family = registry.NewFamily(
	"algebra/module/characteristic_polynomial", familyCNF).WithAbbrev(Abbrev{
	{Name: "powerTraces", Text: "λR:ring_ops(A). λn:num. λP:(num → num → A). λm:num. " +
		"    matrix_trace(R, n, matrix_pow(R, n, P, m))"},
})
