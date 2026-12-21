// family.go — the cochain_complex family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=cochain_complex.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/module/cochain_complex go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package cochain_complex

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cochain_complex.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// cochain_complex/cochain_complex.cnf.pb from the name's basename, and the
// registered entry prefix is `cochain_complex.<Member>`.
var family = registry.NewFamily("algebra/module/cochain_complex", familyCNF).WithAbbrev(Abbrev{
	{Name: "paddedDegree", Text: "λj:num. complex_module(quotient_complex(Q, N), j)"},
})
