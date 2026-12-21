// family.go — the site_isomorphism family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=site_isomorphism.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/site_isomorphism go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package site_isomorphism

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed site_isomorphism.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// site_isomorphism/site_isomorphism.cnf.pb from the name's basename, and the
// registered entry prefix is `site_isomorphism.<Member>`.
var family = registry.NewFamily("category/site/site_isomorphism", familyCNF).WithAbbrev(Abbrev{
	{Name: "site isomorphism", Text: "isomorphism_of_sites(C, J, C', J', Θ)"},
	{Name: "site transport", Text: "site_transport(R, C, J, F, res, C', J', F', res', Θ, θ)"},
	// The indices of a family name points of the site.
	{Name: "sitePoints", Text: "∀i:I. i ∈ X ⇒ site_point(C, J, P(i), a(i))"},
	// A points transport along Θ, with the components μ(i, W).
	{Name: "pointTransport", Text: "site_points_transport(C, X, P, a, X', P', a', Θ, β, μ)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
