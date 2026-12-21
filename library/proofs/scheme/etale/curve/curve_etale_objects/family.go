// family.go — the curve_etale_objects family manifest: the registry handle
// every member registers into, the chapter's abbreviation table, and the
// family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=curve_etale_objects.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=scheme/etale/curve/curve_etale_objects go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package curve_etale_objects

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_etale_objects.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// curve_etale_objects/curve_etale_objects.cnf.pb from the name's basename,
// and the registered entry prefix is `curve_etale_objects.<Member>`.
//
// The statements about the geometric curve read under geometric_curve's
// table: the curve is bound once as X. The table adds the étale site of
// the geometric curve. Its ambient field is the separable closure of the
// geometric function field inside X.ambient, on which the automorphisms
// that act on the site are defined.
var family = registry.NewFamily(
	"scheme/etale/curve/curve_etale_objects", familyCNF).WithOuterAbbrev(
	geometric_curve.ChapterAbbrev).WithAbbrev(Abbrev{
	// The ambient field of the site: the separable closure of the geometric function field in X.ambient.
	{Name: "separableField", Text: "restrict_field(X.ambient, " +
		"    separable_closure(X.ambient, «geometricField»))"},
	// The site of the geometric curve: its category and its covering families.
	{Name: "etaleSite", Text: "curve_etale_category(«separableField», " +
		"    X.coordinate, " +
		"    «geometricChart0», " +
		"    «geometricChart1»)"},
	{Name: "etaleCovers", Text: "curve_etale_coverage(«separableField», " +
		"    X.coordinate, " +
		"    «geometricChart0», " +
		"    «geometricChart1»)"},
	// The geometric curve as an object of its site, the terminal one.
	{Name: "geometricBase", Text: "(«geometricChart0», «geometricChart1», «geometricOverlap»)"},
	// The function field of an object as a ring, and the order of a function at a closed point of the object.
	{Name: "functionRing", Text: "λU:prod(set(A), prod(set(A), set(A))). " +
		"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», U))"},
	{Name: "orderAt", Text: "λU:prod(set(A), prod(set(A), set(A))). " +
		"    regular_point_order(«functionRing»(U), fst(U), fst(snd(U)))"},
	// The polynomials in the coordinate over the closed constants, and their fractions in X.ambient.
	{Name: "closedLine", Text: "polynomial_image(field_ring(«separableField»), " +
		"    algebraic_elements(X.ambient, X.constants), " +
		"    X.coordinate)"},
	{Name: "closedRational", Text: "field_adjoin(X.ambient, " +
		"    algebraic_elements(X.ambient, X.constants), " +
		"    {X.coordinate})"},
	// The function field of an object U and its closed points.
	{Name: "fieldOfU", Text: "etale_chart_field(«separableField», U)"},
	{Name: "pointsOfU", Text: "etale_chart_points(«separableField», U)"},
	// An overlap tuple c of the site: its j-th leg.
	{Name: "leg", Text: "λc:prod(num, " +
		"        num → " +
		"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
		"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
		"λj:num. " +
		"    snd(snd(c, j))"},
	// Over a general base, a field F with two charts A₀ and A₁ glued at t: its étale site, and the
	// morphism from W to U whose map is the inclusion of the function field of U, zero off it.
	{Name: "site", Text: "curve_etale_category(F, t, A₀, A₁)"},
	{Name: "inclusionArrow", Text: "λW:prod(set(A), prod(set(A), set(A))). " +
		"λU:prod(set(A), prod(set(A), set(A))). " +
		"    mk_morphism(W, U, normalize_on(etale_chart_field(F, U), F.zero, λx:A. x))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
