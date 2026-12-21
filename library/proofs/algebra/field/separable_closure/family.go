// family.go — the separable_closure family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=separable_closure.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/field/separable_closure go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package separable_closure

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed separable_closure.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// separable_closure/separable_closure.cnf.pb from the name's basename,
// and the registered entry prefix is `separable_closure.<Member>`.
var family = registry.NewFamily("algebra/field/separable_closure", familyCNF).WithAbbrev(Abbrev{
	{Name: "G", Text: "galois_group(M, K, separable_closure(M, K))"},
})
