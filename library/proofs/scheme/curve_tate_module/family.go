// family.go — the curve_tate_module family manifest: the registry handle
// every member registers into, the chapter's abbreviation table, and the
// family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=curve_tate_module.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=scheme/curve_tate_module go test -run TestRecordFamilyCNF ./library/integrity/gates/

package curve_tate_module

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/kummer_pair"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_tate_module.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// curve_tate_module/curve_tate_module.cnf.pb from the name's basename,
// and the registered entry prefix is `curve_tate_module.<Member>`.
//
// The statements read under kummer_pair's table and, through it,
// geometric_curve's: the curve is bound once as X and the prime as l. The table adds the numbers of the curve over its field of
// constants that the Frobenius is compared with.
var family = registry.NewFamily("scheme/curve_tate_module", familyCNF).WithOuterAbbrev(
	kummer_pair.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "genus", Text: "curve_genus(restrict_ring(field_ring(X.ambient), X.functions), " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "integerNumerator", Text: "curve_integer_numerator( " +
		"    restrict_ring(field_ring(X.ambient), X.functions), " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	// The Frobenius acting on the Tate module of the classes of degree zero, coordinate by coordinate.
	{Name: "frobeniusOnTate", Text: "tate_module_map(«frobeniusOnClasses»)"},
	// The classes of degree zero of the level r, and the valuation at ℓ of their number.
	{Name: "levelCarrier", Text: "λr:num. " +
		"    curve_pic_zero(«levelRing»(r), " +
		"        «levelConstants»(r), " +
		"        «levelChart0»(r), " +
		"        «levelChart1»(r), " +
		"        «levelOverlap»(r))"},
	{Name: "levelValuation", Text: "λr:num. nat_multiplicity(l, card(«levelCarrier»(r)))"},
	// The geometric classes of degree zero the level r brings.
	{Name: "levelImage", Text: "λr:num. image(«toGeometricClass», «levelPicZero»(r).carrier)"},
	// The classes of ℓ-power order the r-th power of the Frobenius fixes.
	{Name: "primaryFixed", Text: "λr:num. " +
		"    {C:set(prod(set(A), set(A))) | " +
		"        C ∈ group_primary_part(«geometricPicZero», l) ∧ «frobeniusPowerOnClasses»(r, C) = C}"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
