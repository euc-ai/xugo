// family.go — the cohomology_long_exact family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=cohomology_long_exact.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/module/cohomology_long_exact go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package cohomology_long_exact

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cohomology_long_exact.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// cohomology_long_exact/cohomology_long_exact.cnf.pb from the name's
// basename, and the registered entry prefix is
// `cohomology_long_exact.<Member>`.
var family = registry.NewFamily("algebra/module/cohomology_long_exact", familyCNF)
