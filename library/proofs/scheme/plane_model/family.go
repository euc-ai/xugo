package plane_model

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed plane_model.cnf.pb
var familyCNF []byte

// family is the family handle. Its table names the terms the chapter's
// statements share. A «pm…» entry is written over a plane model bound as P,
// its parts P.ambient, P.functions, P.constants, P.parameter, P.generator,
// P.equation and P.weight, and a constant field l. A «pd…» entry is written
// over the plane data of the statements that hold for any such data or build
// a model from it: a field M, the constants k, the parameter t, the generator
// z and the weight b.
var family = registry.NewFamily("scheme/plane_model", familyCNF).WithAbbrev(Abbrev{
	{Name: "pmRing", Text: "restrict_ring(field_ring(P.ambient), P.functions)"},
	{Name: "pmRational", Text: "field_adjoin(P.ambient, P.constants, {P.parameter})"},
	{Name: "pmPolynomials", Text: "polynomial_image(field_ring(P.ambient), P.constants, P.parameter)"},
	{Name: "pmInversePolynomials", Text: "polynomial_image(field_ring(P.ambient), " +
		"    P.constants, " +
		"    P.ambient.inv(P.parameter))"},
	{Name: "pmRationalInK", Text: "field_adjoin(restrict_field(P.ambient, P.functions), " +
		"    P.constants, " +
		"    {P.parameter})"},
	{Name: "pmPolynomialsInK", Text: "polynomial_image( " +
		"    field_ring(restrict_field(P.ambient, P.functions)), P.constants, P.parameter)"},
	{Name: "pmGenerator", Text: "monoid_pow(P.ambient.mul, " +
		"    P.ambient.one, " +
		"    P.ambient.inv(P.parameter), " +
		"    P.weight) * " +
		"P.generator"},
	{Name: "pmScaled", Text: "λi:num. " +
		"    COND(i ≤ polynomial_degree(P.equation), " +
		"        monoid_pow(P.ambient.mul, " +
		"            P.ambient.one, " +
		"            P.ambient.inv(P.parameter), " +
		"            P.weight * (polynomial_degree(P.equation) - i)) * " +
		"        P.equation(i), " +
		"        P.ambient.zero)"},
	{Name: "pmChart0", Text: "plane_chart_zero(«pmRing», P.constants, P.parameter, P.generator)"},
	{Name: "pmChart1", Text: "plane_chart_one(restrict_field(P.ambient, P.functions), " +
		"    P.constants, " +
		"    P.parameter, " +
		"    P.generator, " +
		"    P.weight)"},
	{Name: "pmOverlap", Text: "ring_away(«pmRing», «pmChart0», P.parameter)"},
	{Name: "pmImage0", Text: "polynomial_image(field_ring(P.ambient), «pmPolynomials», P.generator)"},
	{Name: "pmImage1", Text: "polynomial_image(field_ring(P.ambient), " +
		"    «pmInversePolynomials», " +
		"    «pmGenerator»)"},
	{Name: "pmPowersZ", Text: "{monoid_pow(P.ambient.mul, P.ambient.one, P.generator, i) | " +
		"    i:num | " +
		"    i < polynomial_degree(P.equation)}"},
	{Name: "pmPowersW", Text: "{monoid_pow(P.ambient.mul, P.ambient.one, «pmGenerator», i) | " +
		"    i:num | " +
		"    i < polynomial_degree(P.equation)}"},
	{Name: "pmPoints", Text: "λX:set(A). " +
		"    algebra_points(restrict_ring(field_ring(P.ambient), X), " +
		"        restrict_ring(field_ring(P.ambient), l), " +
		"        P.constants, " +
		"        λx:A. x)"},
	{Name: "pmCount", Text: "curve_rational_point_count(field_ring(P.ambient), " +
		"    P.constants, " +
		"    l, " +
		"    «pmChart0», " +
		"    «pmChart1», " +
		"    «pmOverlap»)"},
	{Name: "pmExtendedField", Text: "restrict_field(P.ambient, " +
		"    constant_composite(P.ambient, P.functions, l))"},
	{Name: "pmExtendedChart0", Text: "constant_chart(field_ring(P.ambient), l, «pmChart0»)"},
	{Name: "pmExtendedChart1", Text: "constant_chart(field_ring(P.ambient), l, «pmChart1»)"},
	{Name: "pmExtendedOverlap", Text: "constant_chart(field_ring(P.ambient), l, «pmOverlap»)"},
	{Name: "pdRational", Text: "field_adjoin(M, k, {t})"},
	{Name: "pdPolynomials", Text: "polynomial_image(field_ring(M), k, t)"},
	{Name: "pdInversePolynomials", Text: "polynomial_image(field_ring(M), k, M.inv(t))"},
	{Name: "pdGenerator", Text: "monoid_pow(M.mul, M.one, M.inv(t), b) * z"},
	{Name: "pdImage0", Text: "polynomial_image(field_ring(M), «pdPolynomials», z)"},
	{Name: "pdImage1", Text: "polynomial_image(field_ring(M), «pdInversePolynomials», «pdGenerator»)"},
})
