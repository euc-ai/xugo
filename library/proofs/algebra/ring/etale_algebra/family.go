// family.go — the etale_algebra family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=etale_algebra.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/ring/etale_algebra go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package etale_algebra

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed etale_algebra.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// etale_algebra/etale_algebra.cnf.pb from the name's basename, and the
// registered entry prefix is `etale_algebra.<Member>`.
var family = registry.NewFamily("algebra/ring/etale_algebra", familyCNF)
