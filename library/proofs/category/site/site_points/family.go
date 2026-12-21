// family.go — the site_points family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=site_points.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/site_points go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package site_points

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed site_points.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// site_points/site_points.cnf.pb from the name's basename, and the
// registered entry prefix is `site_points.<Member>`.
var family = registry.NewFamily("category/site/site_points", familyCNF)
