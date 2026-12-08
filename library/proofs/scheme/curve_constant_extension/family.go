package curve_constant_extension

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_constant_extension.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("scheme/curve_constant_extension", familyCNF).WithAbbrev(Abbrev{
	{Name: "ambientRing", Text: "restrict_ring(field_ring(M), K)"},
	{Name: "ambientCurveOverLine", Text: "curve_over_line(restrict_field(M, K), k, t, A₀, A₁, A₀₁)"},
	{Name: "ambientCurve", Text: "smooth_finite_curve(restrict_field(M, K), k, t, A₀, A₁, A₀₁)"},
	{Name: "ambientInvertible", Text: "invertible_lattice_pair(«ambientRing», A₀, A₁, A₀₁)"},
	{Name: "scalars", Text: "λX:set(A). restrict_ring(field_ring(M), X)"},
	{Name: "vectors", Text: "λX:set(A). restrict_module(regular_module(field_ring(M)), X)"},
	{Name: "polynomials", Text: "polynomial_image(field_ring(M), k, t)"},
	{Name: "chart", Text: "λX:set(A). constant_chart(field_ring(M), l, X)"},
	{Name: "constants", Text: "finite_constants(field_ring(X.ambient), card(X.constants), r)"},
	{Name: "composite", Text: "constant_composite(X.ambient, X.functions, «constants»)"},
	{Name: "constantsChart", Text: "λC:set(A). constant_chart(field_ring(X.ambient), «constants», C)"},
	// A pair and a class of the curve over K read on the curve over K(l), with
	// its invertible pairs, degree and Pic⁰; Pic⁰ of the curve over K.
	{Name: "extendedPair", Text: "lattice_pair_constant_extension(field_ring(M), l)"},
	{Name: "extendedRing", Text: "«scalars»(constant_composite(M, K, l))"},
	{Name: "extendedClass", Text: "curve_class_constant_extension(field_ring(M), " +
		"    constant_composite(M, K, l), " +
		"    l)"},
	{Name: "extendedInvertible", Text: "invertible_lattice_pair(«extendedRing», " +
		"    «chart»(A₀), " +
		"    «chart»(A₁), " +
		"    «chart»(A₀₁))"},
	{Name: "extendedDegree", Text: "curve_degree(«extendedRing», " +
		"    l, " +
		"    «chart»(A₀), " +
		"    «chart»(A₁), " +
		"    «chart»(A₀₁))"},
	{Name: "extendedPicZero", Text: "curve_pic_zero_group(«extendedRing», " +
		"    l, " +
		"    «chart»(A₀), " +
		"    «chart»(A₁), " +
		"    «chart»(A₀₁))"},
	{Name: "ambientPicZero", Text: "curve_pic_zero_group(«ambientRing», k, A₀, A₁, A₀₁)"},
})
