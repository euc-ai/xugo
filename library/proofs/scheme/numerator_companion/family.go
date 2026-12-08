// family.go — the numerator_companion family manifest: the registry
// handle every member registers into, and the family's ONE shared recorded
// CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=numerator_companion.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=scheme/numerator_companion go test -run TestRecordFamilyCNF ./library/integrity/gates/

package numerator_companion

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed numerator_companion.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// numerator_companion/numerator_companion.cnf.pb from the name's
// basename, and the registered entry prefix is
// `numerator_companion.<Member>`. A statement binds the curve once,
// ∀X:geometric_curve_on(A), as in curve_zeta, whose names for the curve,
// its genus, its counts, its class group and its constant extensions the
// table repeats over X's parts. «integerQ» is the number of constants read as an integer,
// where curve_zeta's «q» is the real. An entry named «extended…» is its
// namesake for the curve with its constants extended to degree r.
var family = registry.NewFamily("scheme/numerator_companion", familyCNF).WithAbbrev(Abbrev{
	{Name: "functionRing", Text: "restrict_ring(field_ring(X.ambient), X.functions)"},
	{Name: "genus", Text: "curve_genus(«functionRing», X.constants, X.chart0, X.chart1, X.overlap)"},
	{Name: "numerator", Text: "curve_zeta_numerator(«functionRing», " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "count", Text: "curve_extension_count(field_ring(X.ambient), " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "integerQ", Text: "int_of_num(card(X.constants))"},
	// The classes of degree zero of the curve.
	{Name: "picZero", Text: "curve_pic_zero(«functionRing», " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "integerNumerator", Text: "curve_integer_numerator(«functionRing», " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	// The companion matrix of the numerator, an integer matrix of size twice the genus.
	{Name: "companion", Text: "curve_numerator_matrix(«functionRing», " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "companionPower", Text: "λr:num. matrix_pow(int_ring, 2 * «genus», «companion», r)"},
	{Name: "constants", Text: "λr:num. finite_constants(field_ring(X.ambient), card(X.constants), r)"},
	{Name: "constantChart", Text: "λr:num. λS:set(A). " +
		"    constant_chart(field_ring(X.ambient), «constants»(r), S)"},
	{Name: "composite", Text: "λr:num. constant_composite(X.ambient, X.functions, «constants»(r))"},
	{Name: "extendedFunctionRing", Text: "λr:num. " +
		"    restrict_ring(field_ring(X.ambient), «composite»(r))"},
	{Name: "extendedCurve", Text: "λr:num. " +
		"    smooth_finite_curve(restrict_field(X.ambient, «composite»(r)), " +
		"        «constants»(r), " +
		"        X.coordinate, " +
		"        «constantChart»(r, X.chart0), " +
		"        «constantChart»(r, X.chart1), " +
		"        «constantChart»(r, X.overlap))"},
	{Name: "extendedGenus", Text: "λr:num. " +
		"    curve_genus(«extendedFunctionRing»(r), " +
		"        «constants»(r), " +
		"        «constantChart»(r, X.chart0), " +
		"        «constantChart»(r, X.chart1), " +
		"        «constantChart»(r, X.overlap))"},
	{Name: "extendedCount", Text: "λr:num. " +
		"    curve_extension_count(field_ring(X.ambient), " +
		"        «constants»(r), " +
		"        «constantChart»(r, X.chart0), " +
		"        «constantChart»(r, X.chart1), " +
		"        «constantChart»(r, X.overlap))"},
	// The classes of degree zero of the curve over the extension of degree r of the constants.
	{Name: "extendedPicZero", Text: "λr:num. " +
		"    curve_pic_zero(«extendedFunctionRing»(r), " +
		"        «constants»(r), " +
		"        «constantChart»(r, X.chart0), " +
		"        «constantChart»(r, X.chart1), " +
		"        «constantChart»(r, X.overlap))"},
	{Name: "extendedIntegerNumerator", Text: "λr:num. " +
		"    curve_integer_numerator(«extendedFunctionRing»(r), " +
		"        «constants»(r), " +
		"        «constantChart»(r, X.chart0), " +
		"        «constantChart»(r, X.chart1), " +
		"        «constantChart»(r, X.overlap))"},
	{Name: "extendedCompanion", Text: "λr:num. " +
		"    curve_numerator_matrix(«extendedFunctionRing»(r), " +
		"        «constants»(r), " +
		"        «constantChart»(r, X.chart0), " +
		"        «constantChart»(r, X.chart1), " +
		"        «constantChart»(r, X.overlap))"},
})
