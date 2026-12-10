// family.go — the site family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=site.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=category/site/site go test -run TestRecordFamilyCNF ./library/integrity/gates/

package site

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed site.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives site/site.cnf.pb
// from the name's basename, and the registered entry prefix is
// `site.<Member>`. The table names, for a sheaf of cochain complexes E,
// its degree-j sheaf, the degree-j sheaf of a second one E', and the
// sheaf of the j-cocycles of E.
var family = registry.NewFamily("category/site/site", familyCNF).WithAbbrev(Abbrev{
	{Name: "complexTerm", Text: "λj:num. λW:A. complex_module(E(W), j)"},
	{Name: "complexTerm'", Text: "λj:num. λW:A. complex_module(E'(W), j)"},
	{Name: "resCycles", Text: "λj:num. λW:A. " +
		"    restrict_module(complex_module(E(W), j), cocycles(E(W), j))"},
})

// ChapterAbbrev is the chapter's table, for the families that state over a
// sheaf of cochain complexes or a resolution.
var ChapterAbbrev = family.ChapterAbbrev()
