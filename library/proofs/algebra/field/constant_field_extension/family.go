package constant_field_extension

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed constant_field_extension.cnf.pb
var familyCNF []byte

// family is the family handle. Its table names what the chapter's
// statements share: the field M read as scalars restricted to a subset,
// as a module over itself and restricted to a subset, the chart over the
// constants l of a subset of M, the span of a subset over a subset of
// scalars, the chart over any subset of constants, and the coordinates of
// an element of the composite of K and l in a basis E.
var family = registry.NewFamily(
	"algebra/field/constant_field_extension", familyCNF).WithAbbrev(Abbrev{
	{Name: "scalars", Text: "λX:set(A). restrict_ring(field_ring(M), X)"},
	{Name: "ambient", Text: "regular_module(field_ring(M))"},
	{Name: "vectors", Text: "λX:set(A). restrict_module(regular_module(field_ring(M)), X)"},
	{Name: "chart", Text: "λX:set(A). constant_chart(field_ring(M), l, X)"},
	{Name: "span", Text: "λX:set(A). λY:set(A). module_span(«scalars»(X), «ambient», Y)"},
	{Name: "chartOver", Text: "λE:set(A). λX:set(A). constant_chart(field_ring(M), E, X)"},
	{Name: "coordinate", Text: "λx:A. λe:A. " +
		"    module_basis_coordinates(«scalars»(K), «vectors»(constant_composite(M, K, l)), E, x, e)"},
})
