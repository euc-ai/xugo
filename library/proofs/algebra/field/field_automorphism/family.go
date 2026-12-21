// family.go — the field_automorphism family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=field_automorphism.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/field/field_automorphism go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package field_automorphism

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed field_automorphism.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// field_automorphism/field_automorphism.cnf.pb from the name's basename, and
// the registered entry prefix is `field_automorphism.<Member>`.
var family = registry.NewFamily("algebra/field/field_automorphism", familyCNF)
