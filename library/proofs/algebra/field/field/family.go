// family.go — the field family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=field.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/field/field go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package field

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed field.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives field/field.cnf.pb
// from the name's basename, and the registered entry prefix is
// `field.<Member>`.
var family = registry.NewFamily("algebra/field/field", familyCNF)
