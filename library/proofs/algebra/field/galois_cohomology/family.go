// family.go — the galois_cohomology family manifest: the registry
// handle every member registers into, and the family's ONE shared
// recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=galois_cohomology.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/field/galois_cohomology go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package galois_cohomology

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed galois_cohomology.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// galois_cohomology/galois_cohomology.cnf.pb from the name's basename,
// and the registered entry prefix is `galois_cohomology.<Member>`.
var family = registry.NewFamily("algebra/field/galois_cohomology", familyCNF).WithAbbrev(Abbrev{
	{Name: "G", Text: "galois_group(M, K, separable_closure(M, K))"},
})
