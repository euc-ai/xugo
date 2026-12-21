// family.go — the function_iterate family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache. Proof files carry entry vars; they never call InstallCNFCache
// — the replay harness installs familyCNF env-side before every
// member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=<function_iterate.MEMBER> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=sets/function_iterate go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package function_iterate

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed function_iterate.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("sets/function_iterate", familyCNF)
