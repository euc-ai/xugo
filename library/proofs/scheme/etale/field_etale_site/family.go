// family.go — the field_etale_site family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=field_etale_site.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=scheme/etale/field_etale_site go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package field_etale_site

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed field_etale_site.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// field_etale_site/field_etale_site.cnf.pb from the name's basename, and
// the registered entry prefix is `field_etale_site.<Member>`.
var family = registry.NewFamily("scheme/etale/field_etale_site", familyCNF).WithAbbrev(Abbrev{
	{Name: "r", Text: "λT:set(A). restrict_ring(field_ring(M), T)"},
	{Name: "inclusion of", Text: "λT:set(A). normalize_on(T, junk, λa:A. a)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
