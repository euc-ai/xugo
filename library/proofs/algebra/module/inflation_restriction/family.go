// family.go — the inflation_restriction family manifest: the registry
// handle every member registers into, and the family's ONE shared
// recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=inflation_restriction.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/module/inflation_restriction go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package inflation_restriction

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed inflation_restriction.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// inflation_restriction/inflation_restriction.cnf.pb from the name's
// basename, and the registered entry prefix is
// `inflation_restriction.<Member>`.
var family = registry.NewFamily("algebra/module/inflation_restriction", familyCNF).WithOuterAbbrev(
	group_cohomology.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "quotientOneTuple", Text: "λx:set(C). family_cons(x, λj:num. quotient_group(G, H).one)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
