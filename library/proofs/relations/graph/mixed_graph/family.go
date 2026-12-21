// family.go — the mixed_graph family manifest: the registry handle
// every member registers into and the family's shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=mixed_graph.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=relations/graph/mixed_graph go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package mixed_graph

import (
	_ "embed"

	_ "github.com/euc-ai/xugo/library/proofs/relations/graph/dag"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed mixed_graph.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("relations/graph/mixed_graph", familyCNF)
