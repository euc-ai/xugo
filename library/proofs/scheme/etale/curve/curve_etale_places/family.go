// family.go — the curve_etale_places family manifest: the registry handle
// every member registers into, the chapter's abbreviation table, and the
// family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=curve_etale_places.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=scheme/etale/curve/curve_etale_places go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package curve_etale_places

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_etale_places.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// curve_etale_places/curve_etale_places.cnf.pb from the name's basename,
// and the registered entry prefix is `curve_etale_places.<Member>`.
//
// The statements read under curve_etale_objects' table, for the étale
// site of the geometric curve: the curve is bound once as X. The table
// adds its geometric points and their lifts.
var family = registry.NewFamily("scheme/etale/curve/curve_etale_places", familyCNF).WithOuterAbbrev(
	geometric_curve.ChapterAbbrev,
	curve_etale_objects.ChapterAbbrev).WithAbbrev(Abbrev{
	// The geometric points of the site, their lifts to an object, and the image of a lift along a morphism.
	{Name: "places", Text: "{V:set(A) | " +
		"    etale_place(«separableField», «geometricChart0», «geometricChart1», V)}"},
	{Name: "placeLifts", Text: "etale_place_lifts(«separableField», " +
		"    «geometricChart0», " +
		"    «geometricChart1»)"},
	{Name: "liftImage", Text: "λV:set(A). " +
		"λf:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
		"λι:(A → A). " +
		"    ι ∘ f.map"},
	// The separable closure of the geometric function field in X.ambient, the carrier of the ambient field.
	{Name: "closure", Text: "separable_closure(X.ambient, «geometricField»)"},
	// The localization D of a subring of F, as a ring.
	{Name: "ringD", Text: "restrict_ring(field_ring(F), D)"},
	// The non-units of a subring V of a field F.
	{Name: "nonUnits", Text: "λF:field_ops(A). λV:set(A). " +
		"    {a:A | a ∈ V ∧ ¬ring_unit(restrict_ring(field_ring(F), V), a)}"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
