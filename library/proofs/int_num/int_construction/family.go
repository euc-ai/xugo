// family.go — the int_construction family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache. Proof files carry entry vars; they never call InstallCNFCache —
// the replay harness installs familyCNF env-side before every member's
// Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=int_construction.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=int_num/int_construction go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package int_construction

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed int_construction.cnf.pb
var familyCNF []byte

// family is the family handle. Its name is the full domain path: the
// recorder locates int_num/int_construction/int_construction.cnf.pb
// from it, and the registered entry prefix is the name's last segment
// (`int_construction.<Member>`).
var family = registry.NewFamily("int_num/int_construction", familyCNF).WithVocabSpec(vocab)
