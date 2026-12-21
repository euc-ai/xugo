// family.go — the site_tensor family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded
// CNF cache.
//
//	XUGO_RECORD_FAMILY=site_tensor.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=tensor/site_tensor go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package site_tensor

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed site_tensor.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// site_tensor/site_tensor.cnf.pb from the name's basename, and the
// registered entry prefix is `site_tensor.<Member>`.
var family = registry.NewFamily("vector/tensor/site_tensor", familyCNF)
