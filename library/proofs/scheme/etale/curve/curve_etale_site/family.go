// family.go — the curve_etale_site family manifest: the registry handle
// every member registers into, the chapter's abbreviation table, and the
// family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=curve_etale_site.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=scheme/etale/curve/curve_etale_site go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package curve_etale_site

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_basis"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_places"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_etale_site.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// curve_etale_site/curve_etale_site.cnf.pb from the name's basename, and
// the registered entry prefix is `curve_etale_site.<Member>`.
//
// The statements read under the tables of the curve families below it,
// for the étale site of the geometric curve: the curve is bound once as
// X. The table adds the étale site of the function field with the functor
// to it, and the overlap tuples of the site.
var family = registry.NewFamily("scheme/etale/curve/curve_etale_site", familyCNF).WithOuterAbbrev(
	geometric_curve.ChapterAbbrev,
	curve_etale_objects.ChapterAbbrev,
	curve_etale_places.ChapterAbbrev,
	curve_etale_basis.ChapterAbbrev).WithAbbrev(Abbrev{
	// The étale site of the function field of the geometric curve, and the functor to it that takes an
	// object to its function field.
	{Name: "fieldSite", Text: "field_etale_site(X.ambient, «geometricField»)"},
	{Name: "generic", Text: "etale_generic_fibre(«separableField»)"},
	// The map of a morphism of that site, cut off to zero outside the function field of an object.
	{Name: "lift", Text: "λh:morphism_triple(set(A), A → A). λW:prod(set(A), prod(set(A), set(A))). " +
		"    normalize_on(etale_chart_field(«separableField», W), «separableField».zero, h.map)"},
	// An overlap tuple c of the site: its source, the object its first p + 1 legs generate together,
	// and h a morphism of the site along which d pulls back to c.
	{Name: "W", Text: "λc:prod(num, " +
		"        num → " +
		"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
		"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
		"    overlap_source(«etaleSite», c)"},
	{Name: "core", Text: "λc:prod(num, " +
		"        num → " +
		"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
		"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
		"λp:num. " +
		"    (generated_subring(field_ring(«separableField»), " +
		"            «geometricChart0», " +
		"            ⋃{image(«leg»(c, j).map, fst(«leg»(c, j).target)):set(A) | j:num | j ≤ p}), " +
		"        generated_subring(field_ring(«separableField»), " +
		"            «geometricChart1», " +
		"            ⋃{image(«leg»(c, j).map, fst(snd(«leg»(c, j).target))):set(A) | j:num | j ≤ p}), " +
		"        generated_subring(field_ring(«separableField»), " +
		"            «geometricOverlap», " +
		"            ⋃{image(«leg»(c, j).map, snd(snd(«leg»(c, j).target))):set(A) | j:num | j ≤ p}))"},
	{Name: "factor", Text: "λc:prod(num, " +
		"        num → " +
		"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
		"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
		"λd:prod(num, " +
		"        num → " +
		"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
		"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
		"λh:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
		"    h ∈ «etaleSite».morphisms ∧ " +
		"    «etaleSite».source(h) = «W»(c) ∧ " +
		"    «etaleSite».target(h) = «W»(d) ∧ " +
		"    c = overlap_pull(«etaleSite», d, h)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
