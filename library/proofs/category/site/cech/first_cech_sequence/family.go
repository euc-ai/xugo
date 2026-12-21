// family.go — the first_cech_sequence family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=first_cech_sequence.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/cech/first_cech_sequence go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package first_cech_sequence

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed first_cech_sequence.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// first_cech_sequence/first_cech_sequence.cnf.pb from the name's basename, and the
// registered entry prefix is `first_cech_sequence.<Member>`.
//
// The chapter reads first_cech's table under its own.
var family = registry.NewFamily(
	"category/site/cech/first_cech_sequence", familyCNF).WithOuterAbbrev(
	first_cech.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "kernel cech", Text: "site_cech_complex(R, C, F', res')"},
	{Name: "quotient cech", Text: "site_cech_complex(R, C, F'', res'')"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
