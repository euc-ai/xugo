// family.go — the decomposition_group family manifest: the registry
// handle every member registers into, and the family's ONE shared
// recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=decomposition_group.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/ring/decomposition_group go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package decomposition_group

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed decomposition_group.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// decomposition_group/decomposition_group.cnf.pb from the name's
// basename, and the registered entry prefix is
// `decomposition_group.<Member>`.
var family = registry.NewFamily("algebra/ring/decomposition_group", familyCNF)
