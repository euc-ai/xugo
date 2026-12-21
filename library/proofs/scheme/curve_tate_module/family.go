// family.go — the curve_tate_module family manifest: the registry handle
// every member registers into, the chapter's abbreviation table, and the
// family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=curve_tate_module.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=scheme/curve_tate_module go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package curve_tate_module

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_tate_module.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// curve_tate_module/curve_tate_module.cnf.pb from the name's basename,
// and the registered entry prefix is `curve_tate_module.<Member>`.
//
// The statements read under geometric_curve's table: the curve is bound
// once as X. The table adds the curve's genus, the Frobenius on the Tate
// module, and the classes of degree zero each level brings.
var family = registry.NewFamily("scheme/curve_tate_module", familyCNF).WithOuterAbbrev(
	geometric_curve.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "genus", Text: "curve_genus(restrict_ring(field_ring(X.ambient), X.functions), " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	// The Frobenius acting on the Tate module of the classes of degree zero, coordinate by coordinate.
	{Name: "frobeniusOnTate", Text: "tate_module_map(«frobeniusOnClasses»)"},
	// The geometric classes of degree zero the level r brings.
	{Name: "levelImage", Text: "λr:num. image(«toGeometricClass», «levelPicZero»(r).carrier)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
