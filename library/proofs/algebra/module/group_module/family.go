// family.go — the group_module family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=group_module.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/module/group_module go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package group_module

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed group_module.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// group_module/group_module.cnf.pb from the name's basename,
// and the registered entry prefix is `group_module.<Member>`.
var family = registry.NewFamily("algebra/module/group_module", familyCNF)
