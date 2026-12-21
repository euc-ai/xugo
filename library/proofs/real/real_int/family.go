// family.go — the real_int family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=real_int.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=real/real_int go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package real_int

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed real_int.cnf.pb
var familyCNF []byte

// family is the family handle. Its name is the full domain path: the
// recorder locates real/real_int/real_int.cnf.pb from it, and the
// registered entry prefix is the name's last segment
// (`real_int.<Member>`).
var family = registry.NewFamily("real/real_int", familyCNF).WithVocabSpec(vocab)
