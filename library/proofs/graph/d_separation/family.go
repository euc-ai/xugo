// family.go — the d_separation family manifest: the registry handle
// every member registers into and the family's shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=d_separation.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=graph/d_separation go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package d_separation

import (
	_ "embed"

	_ "github.com/euc-ai/xugo/library/proofs/graph/dag"
	_ "github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed d_separation.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("graph/d_separation", familyCNF)
