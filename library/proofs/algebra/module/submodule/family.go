// family.go — the submodule family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=submodule.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/module/submodule go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package submodule

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed submodule.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// submodule/submodule.cnf.pb from the name's basename, and the
// registered entry prefix is `submodule.<Member>`.
var family = registry.NewFamily("algebra/module/submodule", familyCNF)
