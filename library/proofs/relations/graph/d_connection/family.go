// family.go — the d_connection family manifest: the registry handle
// every member registers into and the family's shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=d_connection.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=relations/graph/d_connection go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package d_connection

import (
	_ "embed"

	_ "github.com/euc-ai/xugo/library/proofs/datatypes/list"
	_ "github.com/euc-ai/xugo/library/proofs/relations/graph/d_separation"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed d_connection.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("relations/graph/d_connection", familyCNF)
