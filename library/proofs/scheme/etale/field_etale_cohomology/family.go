// family.go — the field_etale_cohomology family manifest: the registry
// handle every member registers into, and the family's ONE shared recorded
// CNF cache.
//
//	XUGO_RECORD_FAMILY=field_etale_cohomology.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=scheme/etale/field_etale_cohomology go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package field_etale_cohomology

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed field_etale_cohomology.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// field_etale_cohomology/field_etale_cohomology.cnf.pb from the name's
// basename, and the registered entry prefix is
// `field_etale_cohomology.<Member>`.
//
// The statements read under field_etale_site's table: the restriction of
// the ring of M to a subset, and the inclusion of a subset as a normalized
// map.
var family = registry.NewFamily("scheme/etale/field_etale_cohomology", familyCNF).WithOuterAbbrev(
	field_etale_site.ChapterAbbrev)
