// family.go — the rational_image family manifest: the registry handle
// every member registers into, and the family's recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=rational_image.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/field/rational_image go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package rational_image

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed rational_image.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/field/rational_image", familyCNF)
