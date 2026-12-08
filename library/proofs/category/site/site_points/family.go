// family.go — the site_points family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=site_points.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=category/site/site_points go test -run TestRecordFamilyCNF ./library/integrity/gates/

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
