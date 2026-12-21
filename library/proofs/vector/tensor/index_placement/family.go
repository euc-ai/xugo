// family.go — the index_placement family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=index_placement.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=tensor/index_placement go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package index_placement

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed index_placement.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// index_placement/index_placement.cnf.pb from the name's basename, and the registered entry
// prefix is `index_placement.<Member>`.
var family = registry.NewFamily("vector/tensor/index_placement", familyCNF).WithAbbrev(Abbrev{
	// The family of labels t places at the site s along z, the zero label at
	// the indices z places elsewhere, and its pack: the label of the site s.
	{Name: "at", Text: "λz:(num → B). λt:(num → num → num). λs:B. λi:num. " +
		"    COND(z(i) = s, t(i), λk:num. 0)"},
	{Name: "pack", Text: "λz:(num → B). λt:(num → num → num). λs:B. label_pack(«at»(z, t, s))"},
})

// ChapterAbbrev is the chapter's table, which placed_networks reads under.
var ChapterAbbrev = family.ChapterAbbrev()
