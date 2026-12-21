// family.go — the first_cech family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=first_cech.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/cech/first_cech go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package first_cech

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed first_cech.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// first_cech/first_cech.cnf.pb from the name's basename, and the
// registered entry prefix is `first_cech.<Member>`.
//
// The chapter reads cech_refinement's table under its own.
var family = registry.NewFamily("category/site/cech/first_cech", familyCNF).WithOuterAbbrev(
	cech_refinement.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "class", Text: "site_cech_class(R, C, J, F, res, U)"},
	{Name: "first", Text: "site_first_cohomology(R, C, J, F, res, U)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
