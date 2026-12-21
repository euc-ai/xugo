// family.go — the resolution family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=resolution.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/module/resolution go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package resolution

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed resolution.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// resolution/resolution.cnf.pb from the name's basename, and the
// registered entry prefix is `resolution.<Member>`.
var family = registry.NewFamily("algebra/module/resolution", familyCNF)
