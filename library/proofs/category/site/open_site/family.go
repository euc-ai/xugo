// family.go — the open_site family manifest: the registry handle every
// member registers into, the chapter's table of the terms its statements
// share, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=open_site.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/open_site go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package open_site

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed open_site.cnf.pb
var familyCNF []byte

// family is the family handle. The table names the inclusion of one open
// set in another as a morphism of the site, the action of a morphism on
// the lifts of a point (the identity), the restriction of a function on
// the points: zero off the smaller set, and the sheaf of locally constant
// real functions on the open sets of T with that restriction, which the
// chapters on the de Rham and singular cohomology of a space read.
var family = registry.NewFamily("category/site/open_site", familyCNF).WithAbbrev(Abbrev{
	{Name: "incl", Text: "λV:set(A). λU:set(A). mk_morphism(V, U, ⊤)"},
	{Name: "push", Text: "λx:A. λf:morphism_triple(set(A), bool). λu:bool. u"},
	{Name: "restrict", Text: "λf:morphism_triple(set(A), bool). λs:(A → D). λx:A. " +
		"    COND(x ∈ f.source, s(x), N.zero)"},
	{Name: "constants", Text: "locally_constant_sheaf(T, regular_module(real_ring))"},
	{Name: "constantRestrict", Text: "λf:morphism_triple(set(A), bool). λs:(A → real). λx:A. " +
		"    COND(x ∈ f.source, s(x), regular_module(real_ring).zero)"},
})

// ChapterAbbrev is the chapter's table, for the families that state over the open site.
var ChapterAbbrev = family.ChapterAbbrev()
