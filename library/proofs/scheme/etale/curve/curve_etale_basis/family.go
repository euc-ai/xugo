// family.go — the curve_etale_basis family manifest: the registry handle
// every member registers into, the chapter's abbreviation table, and the
// family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=curve_etale_basis.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=scheme/etale/curve/curve_etale_basis go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package curve_etale_basis

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_places"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_etale_basis.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// curve_etale_basis/curve_etale_basis.cnf.pb from the name's basename,
// and the registered entry prefix is `curve_etale_basis.<Member>`.
//
// The statements read under curve_etale_objects' and curve_etale_places'
// tables, for the étale site of the geometric curve: the curve is bound
// once as X. The table adds the inclusion of function fields as a
// morphism and the closed points of an object's chart triple.
var family = registry.NewFamily("scheme/etale/curve/curve_etale_basis", familyCNF).WithOuterAbbrev(
	geometric_curve.ChapterAbbrev,
	curve_etale_objects.ChapterAbbrev,
	curve_etale_places.ChapterAbbrev).WithAbbrev(Abbrev{
	// The morphism from W to U whose map of functions is the inclusion of the function field of U.
	{Name: "inclusion", Text: "λW:prod(set(A), prod(set(A), set(A))). " +
		"λU:prod(set(A), prod(set(A), set(A))). " +
		"    mk_morphism(W, " +
		"        U, " +
		"        normalize_on(etale_chart_field(«separableField», U), «separableField».zero, λx:A. x))"},
	// The closed points of the chart triple of an object U, as pairs of chart ideals.
	{Name: "chartPoint", Text: "curve_closed_point(field_ring(«separableField»), " +
		"    fst(U), " +
		"    fst(snd(U)), " +
		"    snd(snd(U)))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
