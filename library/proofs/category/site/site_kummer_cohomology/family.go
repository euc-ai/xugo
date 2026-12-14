// family.go — the site_kummer_cohomology family manifest: the registry handle
// every member registers into, the chapter's shared abbreviations, and the
// family's recorded CNF cache.

package site_kummer_cohomology

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed site_kummer_cohomology.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"category/site/site_kummer_cohomology", familyCNF).WithAbbrev(Abbrev{
	{Name: "sitePoints", Text: "∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))"},
	{Name: "godement", Text: "λF:(A → module_ops(int, D)). λres:(M → D → D). λW:A. " +
		"    godement_complex(int_ring, C, X, P, a, F, res, W)"},
	{Name: "cohom", Text: "λF:(A → module_ops(int, D)). λres:(M → D → D). λW:A. λn:num. " +
		"    sheaf_cohomology(int_ring, C, X, P, a, F, res, W, n)"},
	{Name: "transportAt", Text: "λF:(A → module_ops(int, D)). " +
		"λres:(M → D → D). " +
		"λΘ:functor_ops(A, M, A, M). " +
		"λθ:(A → D → D). " +
		"λβ:(I → I). " +
		"λμ:(I → A → Z → Z). " +
		"λW:A. " +
		"λn:num. " +
		"    cohomology_map(«godement»(F, res, W), " +
		"        λm:num. godement_complex_transport(int_ring, C, X, P, a, F, res, X, P, Θ, θ, β, μ, W), " +
		"        n)"},
})
