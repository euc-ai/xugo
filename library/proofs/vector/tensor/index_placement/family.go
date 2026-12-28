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
	// The family of labels t places at the site s along z, the empty label at
	// the indices z places elsewhere, and its pack: the label of the site s.
	{Name: "at", Text: "λz:(num → B). λt:(num → num → num). λs:B. λi:num. " +
		"    COND(z(i) = s, t(i), λk:num. 0)"},
	{Name: "pack", Text: "λz:(num → B). λt:(num → num → num). λs:B. label_pack(«at»(z, t, s))"},
	// A packed label read back index by index: the label of the index i it
	// holds at the places num_pair(i, k).
	{Name: "unpack", Text: "λp:(num → num). λi:num. λk:num. p(num_pair(i, k))"},
	// The choices of labels from L over the indices z places at the site s,
	// the empty label at the indices placed elsewhere: their packs are the
	// labels of the site s.
	{Name: "fibreChoices", Text: "λz:(num → B). λL:(num → set(num → num)). λs:B. " +
		"    indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, L)"},
})

// ChapterAbbrev is the chapter's table, which placed_networks reads under.
var ChapterAbbrev = family.ChapterAbbrev()
