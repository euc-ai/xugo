// family.go — the finite_sum family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY_CNF=finite_sum.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=algebra/group/finite_sum go test -run TestRecordFamilyCNF ./library/integrity/gates/

package finite_sum

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed finite_sum.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// finite_sum/finite_sum.cnf.pb from the name's basename, and the
// registered entry prefix is `finite_sum.<Member>`.
var family = registry.NewFamily("algebra/group/finite_sum", familyCNF)
